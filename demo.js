/*
  MathTypes page demo: a small JavaScript port of the compiler stages described in Appendix A of the paper
  (lexer, parser, semantic analysis, IR, evaluation) for seven seed types and one seed theorem.
  The paper's verifier dispatches to SymPy; this port recomputes numerically, so it only covers what the
  page's example programs need. It is a demonstration of the interface, not the research code.
*/

/* ---------- expressions (SymPy-style syntax: **, explicit *, sqrt, Abs, Rational, pi) ---------- */
function tokenize(src) {
  const out = []; const re = /\s*(\*\*|[-+*/^(),=]|\d+\.?\d*(?:[eE][-+]?\d+)?|\.\d+|[A-Za-z_]\w*)/y; let i = 0;
  while (i < src.length) {
    re.lastIndex = i; const m = re.exec(src);
    if (!m) { if (/^\s*$/.test(src.slice(i))) break; throw new Error(`cannot parse "${src.slice(i).trim().slice(0, 12)}"`); }
    out.push(m[1]); i = re.lastIndex;
  }
  return out;
}
const FUNCS = { sqrt: Math.sqrt, Abs: Math.abs, abs: Math.abs, sin: Math.sin, cos: Math.cos, tan: Math.tan, exp: Math.exp, log: Math.log, Rational: (a, b) => a / b };
const CONSTS = { pi: Math.PI, E: Math.E };
function parseExpr(src) {
  const t = tokenize(String(src)); let p = 0; const vars = new Set();
  const peek = () => t[p], next = () => t[p++];
  const expect = c => { if (next() !== c) throw new Error(`expected "${c}"`); };
  function add() { let a = mul(); while (peek() === '+' || peek() === '-') { const op = next(), b = mul(), l = a; a = op === '+' ? e => l(e) + b(e) : e => l(e) - b(e); } return a; }
  function mul() { let a = unary(); while (peek() === '*' || peek() === '/') { const op = next(), b = unary(), l = a; a = op === '*' ? e => l(e) * b(e) : e => l(e) / b(e); } return a; }
  function unary() { if (peek() === '-') { next(); const a = unary(); return e => -a(e); } if (peek() === '+') { next(); return unary(); } return pow(); }
  function pow() { const a = atom(); if (peek() === '**' || peek() === '^') { next(); const b = unary(); return e => Math.pow(a(e), b(e)); } return a; }
  function atom() {
    const k = next();
    if (k === undefined) throw new Error('unexpected end of expression');
    if (k === '(') { const a = add(); expect(')'); return a; }
    if (/^[\d.]/.test(k)) { const v = parseFloat(k); return () => v; }
    if (/^[A-Za-z_]/.test(k)) {
      if (peek() === '(') {
        next(); const args = []; if (peek() !== ')') { args.push(add()); while (peek() === ',') { next(); args.push(add()); } } expect(')');
        const f = FUNCS[k]; if (!f) throw new Error(`unknown function ${k}`);
        return e => f(...args.map(a => a(e)));
      }
      if (k in CONSTS) return () => CONSTS[k];
      vars.add(k); return e => { if (!(k in e)) throw new Error(`free symbol ${k}`); return e[k]; };
    }
    throw new Error(`unexpected "${k}"`);
  }
  const f = add(); if (p < t.length) throw new Error(`unexpected "${t[p]}"`);
  return { f, vars: [...vars] };
}
/* an equation "lhs = rhs" becomes lhs - (rhs); a bare expression is read as "expression = 0" */
function parseEquation(src) {
  const parts = String(src).split('=');
  if (parts.length > 2) throw new Error('more than one "=" sign');
  if (parts.length === 1) return parseExpr(src);
  const l = parseExpr(parts[0]), r = parseExpr(parts[1]);
  return { f: e => l.f(e) - r.f(e), vars: [...new Set([...l.vars, ...r.vars])] };
}
const close = (a, b) => Number.isFinite(a) && Number.isFinite(b) && Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(a), Math.abs(b));
/* two expressions agree when they agree on four fixed sample points of their free symbols */
function equivalent(a, b) {
  const names = [...new Set([...a.vars, ...b.vars])];
  for (const s of [0.37, 1.91, -2.43, 5.17]) {
    const env = {}; names.forEach((n, i) => { env[n] = s + i * 0.713; });
    if (!close(a.f(env), b.f(env))) return false;
  }
  return true;
}
function show(v) {
  if (!Number.isFinite(v)) return String(v);
  if (close(v, Math.round(v))) return String(Math.round(v));
  for (let d = 2; d <= 64; d++) if (close(v * d, Math.round(v * d))) return `${Math.round(v * d)}/${d}`;
  return String(+v.toFixed(6));
}
function parseDict(src) {
  try { const o = JSON.parse(String(src).replace(/'/g, '"')); if (o && typeof o === 'object' && !Array.isArray(o)) return o; } catch { /* fall through */ }
  throw new Error('expected a dict such as {\'x\': 5}');
}
const bool = s => { if (/^true$/i.test(s.trim())) return true; if (/^false$/i.test(s.trim())) return false; throw new Error(`expected True or False, got "${s}"`); };

/* ---------- the registry: the seed types this page ports (inputs as in the paper's Table 18) ---------- */
const TYPES = {
  solve_linear: { inputs: ['equation', 'solve_for'], method: 'sympy_solve', run(a, claim) {
    const g = parseEquation(a.equation), x = a.solve_for.trim();
    if (g.vars.some(v => v !== x)) throw new Error(`this port solves for one unknown; found ${g.vars.filter(v => v !== x).join(', ')}`);
    const g0 = g.f({ [x]: 0 }), g1 = g.f({ [x]: 1 }), g2 = g.f({ [x]: 2 }), k = g1 - g0;
    if (!close(g2, g0 + 2 * k)) throw new Error(`the equation is not linear in ${x}`);
    if (close(k, 0)) throw new Error(`the equation does not depend on ${x}`);
    const root = -g0 / k, c = parseExpr(claim.replace(new RegExp(`^\\s*${x}\\s*=`), ''));
    return { ok: close(c.f({}), root), detail: `solve(${a.equation}, ${x}) gives ${show(root)}` };
  } },
  substitute_value: { inputs: ['expr', 'var', 'val'], method: 'sympy_subs', run(a, claim) {
    const e = parseExpr(a.expr), v = parseExpr(a.val), x = a.var.trim(), c = parseExpr(claim);
    const sub = { f: env => e.f({ ...env, [x]: v.f(env) }), vars: [...new Set([...e.vars.filter(n => n !== x), ...v.vars])] };
    const ok = equivalent(sub, c);
    return { ok, detail: sub.vars.length ? `(${a.expr}).subs(${x}, ${a.val}) ${ok ? 'equals' : 'differs from'} the claim` : `(${a.expr}).subs(${x}, ${a.val}) = ${show(sub.f({}))}` };
  } },
  evaluate_expression: { inputs: ['expr', 'assignments'], method: 'sympy_subs_eval', run(a, claim) {
    const e = parseExpr(a.expr), env = {};
    for (const [k, v] of Object.entries(parseDict(a.assignments))) env[k] = parseExpr(String(v)).f({});
    const val = e.f(env);
    return { ok: close(parseExpr(claim).f({}), val), detail: `${a.expr} at ${a.assignments} = ${show(val)}` };
  } },
  integers_in_interval: { inputs: ['lower', 'upper', 'lower_open', 'upper_open'], method: 'verify_integers_in_interval', run(a, claim) {
    const lo = parseExpr(a.lower).f({}), hi = parseExpr(a.upper).f({}), lop = bool(a.lower_open), uop = bool(a.upper_open);
    if (hi - lo > 500) throw new Error('interval too long for this page');
    const want = []; for (let n = Math.ceil(lo); n <= Math.floor(hi); n++) { if ((n === lo && lop) || (n === hi && uop)) continue; want.push(n); }
    const got = (claim.match(/-?\d+/g) || []).map(Number).sort((p, q) => p - q);
    return { ok: got.length === want.length && got.every((n, i) => n === want[i]), detail: `integers in ${lop ? '(' : '['}${show(lo)}, ${show(hi)}${uop ? ')' : ']'}: ${want.join(', ') || 'none'}` };
  } },
  select_answer: { inputs: ['result', 'choices'], method: 'dict_match', run(a, claim) {
    const r = parseExpr(a.result), hits = [];
    for (const [label, v] of Object.entries(parseDict(a.choices))) { try { if (equivalent(parseExpr(String(v)), r)) hits.push(label); } catch { /* a non-numeric choice never matches */ } }
    return { ok: hits.length === 1 && hits[0] === claim.trim(), detail: hits.length ? `${a.result} matches choice ${hits.join(', ')}` : `${a.result} matches no choice` };
  } },
  apply_theorem: { inputs: ['theorem', 'conditions'], claimKey: 'conclusion_claimed', method: 'theorem_lookup', run(a, claim) {
    const th = THEOREMS[a.theorem.trim()]; if (!th) throw new Error(`theorem ${a.theorem} is not in this page's registry`);
    return th(parseDict(a.conditions), claim.trim());
  } },
  translate_to_formal: { inputs: ['natural_language', 'formal_expression'], method: 'none', hatch: true },
  informal_step: { inputs: ['claim', 'justification'], method: 'none', hatch: true, noClaim: true },
};
const THEOREMS = {
  pythagorean_theorem(c, claim) {
    for (const k of ['leg1', 'leg2', 'hypotenuse']) if (!(k in c)) throw new Error(`condition ${k} is missing`);
    const [p, q, h] = ['leg1', 'leg2', 'hypotenuse'].map(k => parseExpr(String(c[k])).f({}));
    const right = close(p * p + q * q, h * h), want = right ? 'right_triangle' : 'not_right_triangle';
    return { ok: claim === want, detail: `${show(p)}**2 + ${show(q)}**2 ${right ? '=' : '!='} ${show(h)}**2` };
  },
};

/* ---------- stages 1 and 2: lexer and parser (thoughts and # lines are comments; a call may span lines) ---------- */
function parse(source) {
  const steps = [], lines = source.split('\n'); let buf = '', startLine = 0;
  for (let i = 0; i < lines.length; i++) {
    let line = lines[i].replace(/<thought>[\s\S]*?<\/thought>/g, '').replace(/<\/?[a-zA-Z][^>]*>/g, '').trim();
    if (!buf && (!line || line.startsWith('#') || line.startsWith('@'))) continue;
    if (!buf) startLine = i + 1;
    buf += (buf ? ' ' : '') + line;
    const quotes = (buf.match(/(?<!\\)"/g) || []).length;
    if (quotes % 2 === 0 && buf.replace(/"(?:[^"\\]|\\.)*"/g, '').split('(').length === buf.replace(/"(?:[^"\\]|\\.)*"/g, '').split(')').length && buf.endsWith(')')) {
      const m = /^([A-Za-z_]\w*)\s*\(([\s\S]*)\)$/.exec(buf);
      if (!m) return { error: { line: startLine, text: `parse error: expected name(param: "value", ...)` } };
      const args = {}, re = /\s*([A-Za-z_]\w*)\s*:\s*"((?:[^"\\]|\\.)*)"\s*(,|$)/y; let p = 0;
      while (p < m[2].length) {
        re.lastIndex = p; const a = re.exec(m[2]);
        if (!a) return { error: { line: startLine, text: `parse error in ${m[1]}: every value is a string in double quotes` } };
        args[a[1]] = a[2]; p = re.lastIndex;
      }
      steps.push({ line: startLine, name: m[1], args }); buf = '';
    }
  }
  if (buf) return { error: { line: startLine, text: 'parse error: unclosed call' } };
  return { steps };
}

/* ---------- stages 3 to 5: semantic analysis against the registry, IR records, evaluation ---------- */
function compile(source) {
  const parsed = parse(source);
  if (parsed.error) return { error: parsed.error };
  if (!parsed.steps.length) return { error: { line: 1, text: 'the program has no typed step' } };
  const ir = [];
  for (const [i, s] of parsed.steps.entries()) {
    const type = TYPES[s.name];
    if (!type) return { error: { line: s.line, text: `unknown type ${s.name}: it is not in this page's registry` } };
    const missing = type.inputs.filter(k => !(k in s.args));
    if (missing.length) return { error: { line: s.line, text: `${s.name} is missing its input ${missing.join(', ')}` } };
    const claimKey = type.claimKey || 'claimed_result';
    if (!type.noClaim && !type.hatch && !(claimKey in s.args)) return { error: { line: s.line, text: `${s.name} must carry ${claimKey}` } };
    const inputs = {}; type.inputs.forEach(k => { inputs[k] = s.args[k]; });
    ir.push({ step_number: i + 1, type_id: s.name, inputs, [claimKey]: s.args[claimKey] ?? null, _line: s.line, _claim: s.args[claimKey], _method: type.method });
  }
  return { ir };
}
function verify(source) {
  const c = compile(source);
  if (c.error) return { error: c.error };
  const report = c.ir.map(rec => {
    const type = TYPES[rec.type_id], base = { n: rec.step_number, type: rec.type_id, method: rec._method, claim: rec._claim, line: rec._line, ir: rec };
    if (type.hatch) return { ...base, verdict: 'UNVERIFIED', detail: 'escape hatch: no check runs' };
    try {
      const r = type.run(rec.inputs, String(rec._claim ?? ''));
      return { ...base, verdict: r.ok ? 'PASS' : 'FAIL', detail: r.detail };
    } catch (e) { return { ...base, verdict: 'ERROR', detail: e.message }; }
  });
  const n = report.length, count = v => report.filter(r => r.verdict === v).length;
  const coverage = (n - count('UNVERIFIED')) / n;
  const stepAccuracy = coverage > 0 ? count('PASS') / (n * coverage) : null;
  return { report, n, pass: count('PASS'), fail: count('FAIL'), unverified: count('UNVERIFIED'), errors: count('ERROR'), coverage, stepAccuracy };
}

/* ---------- the demo box on the page ---------- */
var PROGRAMS = window.MT_PROGRAMS || [];
function pct(v) { return v === null ? 'n/a' : (v * 100).toFixed(v === 1 || v === 0 ? 0 : 1) + '%'; }
function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }

/* click demo: three steps, each claim is a button; the real engine checks the generated program */
var live = document.getElementById('mt-live');
if (live) {
  var claim = ['5', '24', 'A'], timer2 = 0, passEl = document.getElementById('mt-pass');
  var source = function () {
    return '<thought>Solve 3x + 7 = 25 for x.</thought>\n' +
      'solve_linear(equation: "3*x + 7 - 25", solve_for: "x", claimed_result: "' + claim[0] + '")\n' +
      '<thought>Put that x into x**2 - 1.</thought>\n' +
      'substitute_value(expr: "x**2 - 1", var: "x", val: "' + claim[0] + '", claimed_result: "' + claim[1] + '")\n' +
      '<thought>Pick the matching option.</thought>\n' +
      'select_answer(result: "' + claim[1] + '", choices: "{\'A\': \'24\', \'B\': \'35\', \'C\': \'48\'}", claimed_result: "' + claim[2] + '")';
  };
  var draw = function () {
    var r = verify(source()), btns = document.querySelectorAll('#steps button');
    for (var i = 0; i < btns.length; i++) btns[i].className = claim[+btns[i].getAttribute('data-s')] === btns[i].getAttribute('data-v') ? 'sel' : '';
    document.getElementById('use-x').textContent = claim[0]; document.getElementById('use-r').textContent = claim[1];
    r.report.forEach(function (s, i) {
      document.getElementById('v' + i).innerHTML = '<span class="v-' + s.verdict + '">' + (s.verdict === 'PASS' ? '&#10003; PASS' : '&#10007; ' + s.verdict) + '</span> <span class="d">' + esc(s.detail) + '</span>';
    });
    live.textContent = source();
    return r;
  };
  document.getElementById('steps').addEventListener('click', function (ev) {
    var s = ev.target.getAttribute && ev.target.getAttribute('data-s'); if (s === null || s === undefined) return;
    clearTimeout(timer2); claim[+s] = ev.target.getAttribute('data-v'); passEl.textContent = 'edited by you'; draw();
  });
  var resetDemo = function () { clearTimeout(timer2); claim = ['5', '24', 'A']; passEl.textContent = 'pass 1: step 1 fails'; draw(); };
  document.getElementById('mt-reset2').addEventListener('click', resetDemo);
  document.getElementById('mt-repair').addEventListener('click', function () {
    resetDemo(); passEl.textContent = 'pass 1: the diagnostic for step 1 goes back to the model...';
    timer2 = setTimeout(function () { claim = ['6', '35', 'B']; draw(); passEl.textContent = 'pass 2: all three steps pass, answer B'; }, 1600);
  });
  resetDemo();
}

var editor = document.getElementById('mt-source');
if (editor) {
  var out = document.getElementById('mt-report'), sum = document.getElementById('mt-summary');
  var links = document.querySelectorAll('[data-ex]');
  var run = function () {
    var r = verify(editor.value);
    if (r.error) {
      out.innerHTML = '<div class="step"><span class="v v-ERROR">ERROR</span> <b>compile error, line ' + r.error.line + '</b><br><span class="d">' + esc(r.error.text) + '</span></div>';
      sum.textContent = '';
      return;
    }
    out.innerHTML = r.report.map(function (s) {
      return '<div class="step"><span class="v v-' + s.verdict + '">' + s.verdict + '</span> <b>' + s.n + '. ' + esc(s.type) + '</b><br><span class="d">' + esc(s.detail) +
        (s.claim !== undefined && s.verdict !== 'UNVERIFIED' ? '; claimed ' + esc(s.claim) : '') + '</span></div>';
    }).join('');
    sum.textContent = 'coverage ' + pct(r.coverage) + ', step accuracy ' + pct(r.stepAccuracy);
  };
  var load = function (i) {
    editor.value = PROGRAMS[i].source;
    for (var k = 0; k < links.length; k++) links[k].className = k === i ? 'on' : '';
    run();
  };
  for (var k = 0; k < links.length; k++) (function (i) { links[i].addEventListener('click', function (ev) { ev.preventDefault(); load(i); }); })(k);
  var t = 0; editor.addEventListener('input', function () { clearTimeout(t); t = setTimeout(run, 250); });
  load(0);
}

/* results table: switch exam */
var exam = document.getElementById('exam');
if (exam) exam.addEventListener('change', function () {
  var all = document.querySelectorAll('.exam-table');
  for (var i = 0; i < all.length; i++) all[i].style.display = all[i].id === 'tbl-' + exam.value ? '' : 'none';
});
