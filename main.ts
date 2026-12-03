import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const MAXL = 128;
const MAXK = 68;

const eb = new Int32Array(MAXL + 1);
const fb = new Int32Array(MAXL + 1);
const lsFwd = new Uint8Array(MAXK * (MAXL + 1));
const lsBwd = new Uint8Array(MAXK * (MAXL + 2));
const lsCan0 = new Uint8Array(MAXL);
const lsMark = new Int32Array(MAXL + 1);
const lineBuf = new Int8Array(MAXL);
const outBuf = new Int8Array(MAXL);

function solveLineExact(line, L, clue, out) {
  const k = clue.length;
  eb[0] = 0;
  fb[0] = 0;
  for (let i = 0; i < L; i++) {
    eb[i + 1] = eb[i] + (line[i] === EMPTY ? 1 : 0);
    fb[i + 1] = fb[i] + (line[i] === FILLED ? 1 : 0);
  }
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) lsFwd[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W1;
    const prev = (j - 1) * W1;
    lsFwd[row] = 0;
    for (let i = 1; i <= L; i++) {
      let ok = lsFwd[row + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && eb[i] === eb[s]) {
        if (j === 1) ok = lsFwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && lsFwd[prev + s - 1] === 1;
      }
      lsFwd[row + i] = ok ? 1 : 0;
    }
  }
  if (lsFwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) lsBwd[k * W2 + i] = fb[L] === fb[i] ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * W2;
    const next = (j + 1) * W2;
    lsBwd[row + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && lsBwd[row + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && eb[e] === eb[i]) {
        if (j === k - 1) ok = lsBwd[next + e] === 1;
        else ok = e < L && line[e] !== FILLED && lsBwd[next + e + 1] === 1;
      }
      lsBwd[row + i] = ok ? 1 : 0;
    }
  }
  lsCan0.fill(0, 0, L);
  lsMark.fill(0, 0, L + 1);
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (lsFwd[j * W1 + c] === 1 && lsBwd[j * W2 + c + 1] === 1) {
        lsCan0[c] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const row = j * W1;
    const next = (j + 1) * W2;
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      if (eb[e] !== eb[s]) continue;
      if (j === 0 ? lsFwd[s] !== 1 : s < 1 || line[s - 1] === FILLED || lsFwd[row + s - 1] !== 1) continue;
      if (j === k - 1 ? lsBwd[next + e] !== 1 : e >= L || line[e] === FILLED || lsBwd[next + e + 1] !== 1) continue;
      lsMark[s]++;
      lsMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += lsMark[c];
    const f = run > 0;
    const e = lsCan0[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

function verifyGrid(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  for (let y = 0; y < H; y++) {
    const clue = rows[y];
    let run = 0;
    let ci = 0;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === FILLED) run++;
      else if (run > 0) {
        if (ci >= clue.length || clue[ci++] !== run) return false;
        run = 0;
      }
    }
    if (run > 0 && (ci >= clue.length || clue[ci++] !== run)) return false;
    if (ci !== clue.length) return false;
  }
  for (let x = 0; x < W; x++) {
    const clue = cols[x];
    let run = 0;
    let ci = 0;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === FILLED) run++;
      else if (run > 0) {
        if (ci >= clue.length || clue[ci++] !== run) return false;
        run = 0;
      }
    }
    if (run > 0 && (ci >= clue.length || clue[ci++] !== run)) return false;
    if (ci !== clue.length) return false;
  }
  return true;
}

function lineSolve(puzzle, grid, budget = 1e9) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rd = new Uint8Array(H).fill(1);
  const cd = new Uint8Array(W).fill(1);
  let work = 0;
  for (let more = true; more; ) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        const v = grid[y * W + x];
        lineBuf[x] = v;
        if (v === UNKNOWN) unk++;
      }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLineExact(lineBuf, W, rows[y], outBuf)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (outBuf[x] !== lineBuf[x]) {
          grid[y * W + x] = outBuf[x];
          cd[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        const v = grid[y * W + x];
        lineBuf[y] = v;
        if (v === UNKNOWN) unk++;
      }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLineExact(lineBuf, H, cols[x], outBuf)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (outBuf[y] !== lineBuf[y]) {
          grid[y * W + x] = outBuf[y];
          rd[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: verifyGrid(puzzle, grid) ? 'solved' : 'contradiction', work };
}

function guidedSearch(puzzle, startGrid, pR, pC, budget) {
  const { width: W, height: H } = puzzle;
  let work = 0;
  let out = false;
  function visit(grid) {
    if (out) return null;
    const r = lineSolve(puzzle, grid, budget - work);
    work += r.work;
    if (work > budget) {
      out = true;
      return null;
    }
    if (r.status === 'contradiction') return null;
    if (r.status === 'solved') return grid;
    let best = -1;
    let bestN = 1e9;
    let bestConf = -1;
    let bestVal = FILLED;
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n <= bestN) {
        for (let x = 0; x < W; x++) {
          const i = y * W + x;
          if (grid[i] !== UNKNOWN) continue;
          const a = pR[i] * pC[i];
          const b = (1 - pR[i]) * (1 - pC[i]);
          const p = a + b > 0 ? a / (a + b) : 0.5;
          const c = Math.abs(p - 0.5);
          if (n < bestN || c > bestConf) {
            bestN = n;
            bestConf = c;
            best = i;
            bestVal = p >= 0.5 ? FILLED : EMPTY;
          }
        }
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n <= bestN) {
        for (let y = 0; y < H; y++) {
          const i = y * W + x;
          if (grid[i] !== UNKNOWN) continue;
          const a = pR[i] * pC[i];
          const b = (1 - pR[i]) * (1 - pC[i]);
          const p = a + b > 0 ? a / (a + b) : 0.5;
          const c = Math.abs(p - 0.5);
          if (n < bestN || c > bestConf) {
            bestN = n;
            bestConf = c;
            best = i;
            bestVal = p >= 0.5 ? FILLED : EMPTY;
          }
        }
      }
    }
    if (best < 0) return null;
    for (const v of [bestVal, bestVal === FILLED ? EMPTY : FILLED]) {
      const g2 = grid.slice();
      g2[best] = v;
      const ans = visit(g2);
      if (ans) return ans;
      if (out) return null;
    }
    return null;
  }
  return visit(startGrid.slice());
}

const c0arr = new Float64Array(MAXL);
const pp1 = new Float64Array(MAXL + 1);
const dp = new Float64Array(MAXK * (MAXL + 1));
const take = new Uint8Array(MAXK * (MAXL + 1));

function projLine(w, fixed, L, clue, out) {
  const k = clue.length;
  if (k === 0) {
    out.fill(0, 0, L);
    return;
  }
  const INF = 1e18;
  const BIG = 1e9;
  let s0 = 0;
  dp[0] = 0;
  for (let i = 0; i < L; i++) {
    const v0 = fixed[i] === FILLED ? BIG : 0;
    c0arr[i] = v0;
    s0 += v0;
    dp[i + 1] = s0;
    pp1[i + 1] = pp1[i] + (fixed[i] === EMPTY ? BIG : 1 - 2 * w[i]);
  }
  const W1 = L + 1;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 0; i < len; i++) dp[row + i] = INF;
    for (let i = len; i <= L; i++) {
      const opt0 = dp[row + i - 1] + c0arr[i - 1];
      const s = i - len;
      const opt1 =
        j === 1
          ? dp[s] + (pp1[i] - pp1[s])
          : s >= 1
            ? dp[prev + s - 1] + c0arr[s - 1] + (pp1[i] - pp1[s])
            : INF;
      if (opt1 < opt0) {
        dp[row + i] = opt1;
        take[row + i] = 1;
      } else {
        dp[row + i] = opt0;
        take[row + i] = 0;
      }
    }
  }
  out.fill(0, 0, L);
  let j = k;
  let i = L;
  while (j > 0 && i > 0) {
    if (take[j * W1 + i]) {
      const len = clue[j - 1];
      for (let t = i - len; t < i; t++) out[t] = 1;
      i = i - len - 1;
      j--;
    } else i--;
  }
}

const b1 = new Float64Array(MAXL);
const b0 = new Float64Array(MAXL);
const bp = new Float64Array(MAXL + 1);
const bz = new Int32Array(MAXL + 1);
const fwd = new Float64Array(MAXK * (MAXL + 1));
const bwd = new Float64Array(MAXK * (MAXL + 1));

function lineMarginals(fixed, clue, pIn, outP, eps) {
  const L = fixed.length;
  const k = clue.length;
  if (k === 0) {
    for (let i = 0; i < L; i++) {
      if (fixed[i] === FILLED) return false;
      outP[i] = 0;
    }
    return true;
  }
  bp[0] = 1;
  bz[0] = 0;
  for (let i = 0; i < L; i++) {
    let a;
    let b;
    if (fixed[i] === FILLED) {
      a = 1;
      b = 0;
    } else if (fixed[i] === EMPTY) {
      a = 0;
      b = 1;
    } else {
      a = pIn[i] < eps ? eps : pIn[i] > 1 - eps ? 1 - eps : pIn[i];
      b = 1 - a;
    }
    b1[i] = a;
    b0[i] = b;
    if (a === 0) {
      bz[i + 1] = bz[i] + 1;
      bp[i + 1] = bp[i];
    } else {
      bz[i + 1] = bz[i];
      bp[i + 1] = bp[i] * a;
    }
  }
  const W1 = L + 1;
  fwd[0] = 1;
  for (let i = 1; i <= L; i++) fwd[i] = fwd[i - 1] * b0[i - 1];
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const row = j * W1;
    const prev = (j - 1) * W1;
    fwd[row] = 0;
    for (let i = 1; i <= L; i++) {
      let val = fwd[row + i - 1] * b0[i - 1];
      const s = i - len;
      if (s >= 0 && bz[i] === bz[s]) {
        const bw = bp[i] / bp[s];
        if (j === 1) val += bw * fwd[s];
        else if (s >= 1) val += bw * b0[s - 1] * fwd[prev + s - 1];
      }
      fwd[row + i] = val;
    }
  }
  const Z = fwd[k * W1 + L];
  if (!(Z > 0)) return false;
  bwd[k * W1 + L] = 1;
  for (let i = L - 1; i >= 0; i--) bwd[k * W1 + i] = bwd[k * W1 + i + 1] * b0[i];
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const row = j * W1;
    const next = (j + 1) * W1;
    bwd[row + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let val = b0[i] * bwd[row + i + 1];
      const e = i + len;
      if (e <= L && bz[e] === bz[i]) {
        const bw = bp[e] / bp[i];
        if (j === k - 1) val += bw * bwd[next + e];
        else if (e < L) val += bw * b0[e] * bwd[next + e + 1];
      }
      bwd[row + i] = val;
    }
  }
  for (let c = 0; c < L; c++) {
    if (b0[c] === 0) {
      outP[c] = 1;
      continue;
    }
    if (b1[c] === 0) {
      outP[c] = 0;
      continue;
    }
    let emptyW = 0;
    for (let j = 0; j <= k; j++) emptyW += fwd[j * W1 + c] * bwd[j * W1 + c + 1];
    let pe = (b0[c] * emptyW) / Z;
    if (pe < 0) pe = 0;
    if (pe > 1) pe = 1;
    outP[c] = 1 - pe;
  }
  return true;
}

function runBP(puzzle, grid, pR, pC, itN, eps, damp) {
  const { width: W, height: H, rows, cols } = puzzle;
  const maxD = Math.max(W, H);
  const tmpIn = new Float64Array(maxD);
  const tmpOut = new Float64Array(maxD);
  const line = new Int8Array(maxD);
  for (let it = 0; it < itN; it++) {
    for (let y = 0; y < H; y++) {
      let unk = 0;
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        line[x] = grid[i];
        if (!grid[i]) unk++;
        tmpIn[x] = pC[i];
      }
      if (!unk) continue;
      if (!lineMarginals(line.subarray(0, W), rows[y], tmpIn.subarray(0, W), tmpOut, eps)) return false;
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (grid[i]) continue;
        const post = tmpOut[x];
        const cin = tmpIn[x] < eps ? eps : tmpIn[x] > 1 - eps ? 1 - eps : tmpIn[x];
        const a = post * (1 - cin);
        const b = (1 - post) * cin;
        pR[i] = damp * (a / (a + b)) + (1 - damp) * pR[i];
      }
    }
    for (let x = 0; x < W; x++) {
      let unk = 0;
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        line[y] = grid[i];
        if (!grid[i]) unk++;
        tmpIn[y] = pR[i];
      }
      if (!unk) continue;
      if (!lineMarginals(line.subarray(0, H), cols[x], tmpIn.subarray(0, H), tmpOut, eps)) return false;
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        if (grid[i]) continue;
        const post = tmpOut[y];
        const cin = tmpIn[y] < eps ? eps : tmpIn[y] > 1 - eps ? 1 - eps : tmpIn[y];
        const a = post * (1 - cin);
        const b = (1 - post) * cin;
        pC[i] = damp * (a / (a + b)) + (1 - damp) * pC[i];
      }
    }
  }
  return true;
}

function safeBPDecimate(puzzle, base, thresh, maxSteps, eps) {
  const N = puzzle.width * puzzle.height;
  const fixed = base.slice();
  const pR = new Float64Array(N).fill(0.5);
  const pC = new Float64Array(N).fill(0.5);
  for (let step = 0; step < maxSteps; step++) {
    if (!runBP(puzzle, fixed, pR, pC, step === 0 ? 28 : 4, eps, 0.45)) {
      fixed.set(base);
      pR.fill(0.5);
      pC.fill(0.5);
      runBP(puzzle, fixed, pR, pC, 25, eps, 0.45);
      return { fixed, pR, pC, solved: false };
    }
    const agree = [];
    for (let i = 0; i < N; i++) {
      if (fixed[i]) continue;
      if ((pR[i] - 0.5) * (pC[i] - 0.5) > 0) {
        const sVal = Math.min(Math.abs(pR[i] - 0.5), Math.abs(pC[i] - 0.5));
        if (sVal > thresh) agree.push([sVal, i, pR[i] > 0.5 ? FILLED : EMPTY]);
      }
    }
    if (agree.length === 0) break;
    agree.sort((x, y) => y[0] - x[0]);
    const lim = Math.min(20, Math.max(1, agree.length >> 3));
    const snap = fixed.slice();
    for (let j = 0; j < lim; j++) fixed[agree[j][1]] = agree[j][2];
    const r = lineSolve(puzzle, fixed);
    if (r.status === 'solved') return { fixed, pR, pC, solved: true };
    if (r.status === 'contradiction') {
      fixed.set(snap);
      break;
    }
  }
  return { fixed, pR, pC, solved: false };
}

function runRRRBudget(puzzle, fixed, pR, pC, runs, opBudget, seedBase) {
  const { width: W, height: H, rows, cols } = puzzle;
  const N = W * H;
  const rowActive = [];
  const colActive = [];
  for (let y = 0; y < H; y++) {
    for (let c = 0; c < W; c++) {
      if (!fixed[y * W + c]) {
        rowActive.push(y);
        break;
      }
    }
  }
  for (let c = 0; c < W; c++) {
    for (let y = 0; y < H; y++) {
      if (!fixed[y * W + c]) {
        colActive.push(c);
        break;
      }
    }
  }
  const costPerIt = Math.max(1, rowActive.length + colActive.length);
  const maxTotalIters = Math.max(1, Math.floor(opBudget / costPerIt));
  const xR = new Float64Array(N);
  const xC = new Float64Array(N);
  const aR = new Uint8Array(N);
  const aC = new Uint8Array(N);
  const bestAR = new Uint8Array(N);
  for (let i = 0; i < N; i++) if (fixed[i] === FILLED) { aR[i] = 1; aC[i] = 1; bestAR[i] = 1; }
  const maxD = Math.max(W, H);
  const wBuf = new Float64Array(maxD);
  const fBuf = new Int8Array(maxD);
  const oBuf = new Uint8Array(maxD);
  let rng = (1234567 + seedBase * 65537) >>> 0;
  const rand = () => {
    rng = (rng * 1664525 + 1013904223) >>> 0;
    return rng / 4294967296;
  };
  let minD = N + 1;
  let usedIters = 0;
  for (const { beta, frac, bpMix } of runs) {
    const itLim = Math.max(1, Math.floor(maxTotalIters * frac));
    for (let i = 0; i < N; i++) {
      if (fixed[i] === FILLED) {
        xR[i] = 1;
        xC[i] = 1;
      } else if (fixed[i] === EMPTY) {
        xR[i] = 0;
        xC[i] = 0;
      } else {
        xR[i] = bpMix * pR[i] + (1 - bpMix) * rand();
        xC[i] = bpMix * pC[i] + (1 - bpMix) * rand();
      }
    }
    for (let it = 0; it < itLim && usedIters < maxTotalIters; it++, usedIters++) {
      for (let ri = 0; ri < rowActive.length; ri++) {
        const y = rowActive[ri];
        for (let c = 0; c < W; c++) {
          wBuf[c] = xR[y * W + c];
          fBuf[c] = fixed[y * W + c];
        }
        projLine(wBuf, fBuf, W, rows[y], oBuf);
        for (let c = 0; c < W; c++) aR[y * W + c] = oBuf[c];
      }
      for (let ci = 0; ci < colActive.length; ci++) {
        const c = colActive[ci];
        for (let y = 0; y < H; y++) {
          wBuf[y] = xC[y * W + c];
          fBuf[y] = fixed[y * W + c];
        }
        projLine(wBuf, fBuf, H, cols[c], oBuf);
        for (let y = 0; y < H; y++) aC[y * W + c] = oBuf[y];
      }
      let diff = 0;
      for (let i = 0; i < N; i++) if (aR[i] !== aC[i]) diff++;
      if (diff < minD) {
        minD = diff;
        bestAR.set(aR);
      }
      if (diff === 0) {
        const out = new Int8Array(N);
        for (let i = 0; i < N; i++) out[i] = aR[i] ? FILLED : EMPTY;
        return { sol: out, bestAR };
      }
      for (let i = 0; i < N; i++) {
        if (fixed[i] !== UNKNOWN) continue;
        const b = 0.5 * (2 * aR[i] - xR[i] + 2 * aC[i] - xC[i]);
        xR[i] += beta * (b - aR[i]);
        xC[i] += beta * (b - aC[i]);
      }
    }
  }
  return { sol: null, bestAR };
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const parse = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(parse),
    cols: lines.slice(1 + height, 1 + height + width).map(parse),
  };
}

function solveAll(puzzles) {
  const states = puzzles.map((puzzle, idx) => {
    const N = puzzle.width * puzzle.height;
    const base = new Int8Array(N);
    const r0 = lineSolve(puzzle, base);
    if (r0.status === 'solved') return { puzzle, sol: base };

    const d1 = safeBPDecimate(puzzle, base, 0.468, 45, 0.025);
    if (d1.solved) return { puzzle, sol: d1.fixed };
    let unk = 0;
    for (const v of d1.fixed) if (!v) unk++;
    if (unk <= 350) {
      const sr = guidedSearch(puzzle, d1.fixed, d1.pR, d1.pC, 12000);
      if (sr) return { puzzle, sol: sr };
    }
    const rrr1 = runRRRBudget(
      puzzle,
      d1.fixed,
      d1.pR,
      d1.pC,
      [
        { beta: 0.65, frac: 0.65, bpMix: 1.0 },
        { beta: 0.78, frac: 0.35, bpMix: 0.6 },
      ],
      220000,
      idx,
    );
    if (rrr1.sol) return { puzzle, sol: rrr1.sol };
    return { puzzle, sol: null, base, bestAR: rrr1.bestAR };
  });

  const unsolved = states.filter((s) => !s.sol);
  if (unsolved.length > 0) {
    const budgetPer = Math.floor(320000 / unsolved.length);
    for (let u = 0; u < unsolved.length; u++) {
      const st = unsolved[u];
      const d2 = safeBPDecimate(st.puzzle, st.base, 0.492, 45, 0.03);
      if (d2.solved) {
        st.sol = d2.fixed;
        continue;
      }
      let unk = 0;
      for (const v of d2.fixed) if (!v) unk++;
      if (unk <= 350) {
        const sr = guidedSearch(st.puzzle, d2.fixed, d2.pR, d2.pC, 15000);
        if (sr) {
          st.sol = sr;
          continue;
        }
      }
      const rrr2 = runRRRBudget(
        st.puzzle,
        d2.fixed,
        d2.pR,
        d2.pC,
        [
          { beta: 0.5, frac: 0.45, bpMix: 0.85 },
          { beta: 0.85, frac: 0.35, bpMix: 0.4 },
          { beta: 0.35, frac: 0.2, bpMix: 0.0 },
        ],
        budgetPer,
        u + 100,
      );
      if (rrr2.sol) {
        st.sol = rrr2.sol;
        continue;
      }
      const fbGrid = new Int8Array(st.puzzle.width * st.puzzle.height);
      for (let i = 0; i < fbGrid.length; i++) fbGrid[i] = st.bestAR[i] ? FILLED : EMPTY;
      st.sol = fbGrid;
    }
  }
  return states.map((s) => s.sol);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => readPuzzle(readFileSync(`${I}/${id}/puzzle.txt`, 'utf8')));
const sols = solveAll(puzzles);
for (let idx = 0; idx < ids.length; idx++) {
  const id = ids[idx];
  const { width: W, height: H } = puzzles[idx];
  const grid = sols[idx];
  const rowsOut = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    rowsOut.push(row);
  }
  mkdirSync(`${O}/${id}`, { recursive: true });
  writeFileSync(`${O}/${id}/solution.txt`, rowsOut.join('\n') + '\n');
}
