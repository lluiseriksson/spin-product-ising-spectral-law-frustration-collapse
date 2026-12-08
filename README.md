# Exact Spin-Product Spectral Law, Harary-Balanced Bipartite Rigidity, Clifford/Hadamard/Paley Frustration Saturation, and Finite-Drive Curvature Thresholds for Weighted and Signed $n$-Qubit Ising Lindblad Semigroups

- **Canonical AIRR Research Record:** [`ARR-2026-673TF4ED8A9Z3TRY`](https://airr.science/papers/ARR-2026-673TF4ED8A9Z3TRY/)
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)
- **License:** MIT

## Main Results

1. **Theorem 1 (Exact Complete $2^m$-Eigenvalue Spin-Product Spectral Law & Convex/Concave Sandwich):**
   For every cut $\emptyset\neq A\subsetneq V$, arbitrary heterogeneous local rates $\gamma_v > 0$, and arbitrary real couplings $J_{uv}\in\mathbb{R}$, the $2^m\times 2^m$ weighted hypercube cut-block $S_{A,\epsilon}$ has its complete $2^m$-element spectrum (counting multiplicities) in exact bijection with $s\in\{\pm 1\}^{V\setminus A}$ via the unique real roots of $F_s(\lambda) = \sum_{r\in V\setminus A}\gamma_r(s_r\sqrt{\lambda^2/4+w_r^2}-\lambda/2) - \Gamma_A\lambda = 0$, with exact dressed product eigenvectors, $\mathbb{Z}_2$ Harary gauge invariance, and sharp convex/concave two-sided sandwich in $(W_{1,\gamma}, W_{2,\gamma})$.
2. **Theorem 2 (Universal $\ell^1$-Degree Ceiling & Harary-Balanced Bipartite Rigidity):**
   $\kappa_{\mathrm{ent}}(G,J) \le D/\sqrt{2}$ ($D = \max_v \sum_u |J_{vu}|$), with equality **if and only if** $(G,J)$ contains a Harary-balanced, bipartite, $D$-$\ell^1$-regular connected component—instantly solving all ferromagnetic $d$-regular bipartite graphs ($Q_d^+$, even tori, $K_{d,d}^+$).
3. **Theorem 3 (Universal Spectral-Radius Master Bound & Orthogonal Star-Floor Saturation):**
   $\kappa_{\mathrm{ent}}(G,J) \le \min(\sqrt{\Delta/(\Delta+1)},\sqrt{(n-1)/n})\|J\|_{\mathrm{op}}$, proving exact Star-floor saturation $\kappa_{\mathrm{ent}} = d/\sqrt{d+1}$ across all Hadamard bipartite graphs $K_{d,d}^{H_d}$, all $d$-dimensional Jordan–Wigner $\pi$-flux hypercubes $Q_d^\pi$, and all Paley/Conference signed complete graphs $K_n^\sigma$, alongside the universal $O(\sqrt{d})$ Ramanujan barrier (via Marcus–Spielman–Srivastava signings) and rigorous $\Theta(\sqrt{n})$ Sherrington–Kirkpatrick spin-glass confinement.
4. **Theorem 4 (Exact $K_{a,b}^+$ 4-Line Law & Sharp $K_{2,m}^{(k)}$ Frustration Phase Transition):**
   $\kappa_{\mathrm{ent}}(K_{a,b}^+) = \sqrt{ab^2/(a+b)}$ for all $1\le a\le b$, and exact closed-form solution for every gauge class of signed $K_{2,m}^{(k)}$ with a sharp first-order GHZ-to-Star phase transition inside the $O(1)$ band $\frac{m}{2}+1 < r_c(m) < \frac{m}{2}+\frac{3}{2}$ ($m\ge 9$).
5. **Theorem 5 (Exact Finite-$\Omega$ Positivity Threshold & Star-vs-GHZ Scale Reversal):**
   Exact finite-drive positivity threshold $\Omega_c(G,J)$, factor-of-$2$ Clifford sandwich, compact limiting Star Jacobi operator $T_\infty$, and exact scale reversal between finite-$\Omega$ onset ($\Omega_c^{\mathrm{Star}}=\Theta(d^{-1/2}) \ll \Omega_c^{\mathrm{GHZ}}=\Theta(1)$) and strong-drive collapse.

## Three-Layer Machine-Checked Verification

- **Layer 1 — Constructive Standalone `Init`-only Lean 4.36.0 (`lean/SpinProductIsingSpectralLaw.lean`):**
  34/34 substantive theorems compiled with `lean -DwarningAsError=true` (`0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`, `0 Mathlib`).
- **Layer 2 — AST-Audited Zero-Float Exact $\mathbb{Q}$ Suite (`verify/verify_zero_float.py`):**
  6/6 suites (`ZERO_FLOAT_AST_CLEAN`, 28,178 signed cut-block sectors certified over exact $\mathbb{Q}$, master SHA-256 `fc6b434bba958456bc7745c2417034d4091b0ee81e4d891ddcf13eb8ced7e491`).
- **Layer 3 — Benchmarks, Figures & Tests (`scripts/`, `tests/test_c32.py`):**
  6/6 `pytest` checks passing; reproduces all tables and figures (`paper/fig1_*.pdf`, `paper/fig2_*.pdf`).

## Reproduce

```bash
lean -DwarningAsError=true lean/SpinProductIsingSpectralLaw.lean
python3 verify/verify_zero_float.py
python3 scripts/reproduce_numerics.py
python3 scripts/generate_figures.py
pytest -q tests/test_c32.py
```
