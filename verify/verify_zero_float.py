#!/usr/bin/env python3
"""AST-audited zero-float exact Q / Q(i) verification suite for Cycle 32:
Exact Spin-Product Spectral Law, Harary-Balanced Bipartite Rigidity,
Clifford/Hadamard/Paley Frustration Saturation, and Finite-Drive Curvature
Thresholds for Weighted and Signed n-Qubit Ising Lindblad Semigroups.
Canonical Record: ARR-2026-673TF4ED8A9Z3TRY
"""

import ast
from fractions import Fraction
import hashlib
from itertools import product
import json
import pathlib
import sys

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


def is_psd_exact(mat):
    """Exact rational LDL^T / Sylvester positive-semidefiniteness check over Q.
    Returns (is_psd: bool, rank: int, min_pivot: Fraction)."""
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    rank = 0
    min_piv = None
    for k in range(n):
        piv = A[k][k]
        if piv < ZERO:
            return False, rank, piv
        if piv == ZERO:
            for j in range(k + 1, n):
                if A[k][j] != ZERO or A[j][k] != ZERO:
                    return False, rank, ZERO
            continue
        rank += 1
        if min_piv is None or piv < min_piv:
            min_piv = piv
        inv_piv = ONE / piv
        for i in range(k + 1, n):
            lik = A[i][k]
            if lik == ZERO:
                continue
            factor = lik * inv_piv
            for j in range(i, n):
                val = A[i][j] - factor * A[k][j]
                A[i][j] = val
                A[j][i] = val
            A[i][k] = ZERO
    return True, rank, (min_piv if min_piv is not None else ZERO)


def is_pd_exact(mat):
    ok, rank, min_piv = is_psd_exact(mat)
    return ok and rank == len(mat) and min_piv > ZERO


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    klen = len(B)
    out = [[ZERO] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        for k in range(klen):
            aik = Ai[k]
            if aik == ZERO:
                continue
            Bk = B[k]
            for j in range(m):
                out[i][j] += aik * Bk[j]
    return out


def mat_trace(A):
    return sum((A[i][i] for i in range(len(A))), ZERO)


def rational_sqrt_interval(r, steps=45):
    """Given r >= 0 in Q, returns exact rational interval (lo, hi) with lo^2 <= r <= hi^2."""
    if r == ZERO:
        return ZERO, ZERO
    lo = ZERO
    hi = r if r >= ONE else ONE
    while hi * hi < r:
        hi = hi * 2
    for _ in range(steps):
        mid = (lo + hi) / 2
        if mid * mid <= r:
            lo = mid
        else:
            hi = mid
    assert lo * lo <= r <= hi * hi
    return lo, hi


def cert_cut_block_upper_bound_exact(p, w_list, mu):
    """Exact Q certificate that lambda_max(S_{A,eps})^2 <= mu (for uniform gamma=1).
    Uses exact rational interval evaluation of F_+(sqrt(mu)) <= 0:
    sum_r (sqrt(mu/4 + w_r^2) - sqrt(mu)/2) <= p * sqrt(mu)
    <=> sum_r sqrt(mu/4 + w_r^2) <= (p + m_eff/2) * sqrt(mu) (only active w_r != 0).
    Even cleaner: with exact rational sqrt bounds hi_r >= sqrt(mu/4 + w_r^2) and
    lo_u <= sqrt(mu)/2, if sum_r (hi_r - lo_u) <= 2*p*lo_u then STRICTLY lambda_max^2 <= mu!
    For exact boundary equality (when lambda_max^2 == mu exactly), checks exact
    rational pencil mu*D - X_w D^{-1} X_w >= 0 (or exact closed-form check when all
    nonzero |w_r| are equal!).
    """
    active = [abs(Fraction(x)) for x in w_list if x != 0]
    m_eff = len(active)
    if m_eff == 0:
        return True, "zero"
    # Fast exact Jensen check: if m_eff * W2 / (p*(p + m_eff)) <= mu, certified immediately!
    W2 = sum((x * x for x in active), ZERO)
    if m_eff * W2 <= mu * p * (p + m_eff):
        return True, "jensen"
    # Check uniform-weight exact case:
    if len(set(active)) == 1:
        w0 = active[0]
        exact_lam2 = Fraction(m_eff * m_eff, p * (p + m_eff)) * w0 * w0
        return exact_lam2 <= mu, "uniform_exact"
    # Exact rational interval certificate on F_+(sqrt(mu)) <= 0:
    u_lo, u_hi = rational_sqrt_interval(mu / 4, steps=55)
    lhs_hi = ZERO
    for wr in active:
        _, s_hi = rational_sqrt_interval(mu / 4 + wr * wr, steps=55)
        lhs_hi += s_hi - u_lo
    if lhs_hi <= 2 * p * u_lo:
        return True, "interval"
    # Exact rational matrix pencil fallback: mu*D - X_w D^{-1} X_w >= 0 on 2^{m_eff} states
    dim = 1 << m_eff
    D = [Fraction(p + bin(st).count("1"), 1) for st in range(dim)]
    D_inv = [ONE / d for d in D]
    # Build P = mu*D - X_w D^{-1} X_w
    P = [[ZERO] * dim for _ in range(dim)]
    for st in range(dim):
        P[st][st] += mu * D[st]
        for i in range(m_eff):
            nbr = st ^ (1 << i)
            wi = active[i]
            di_inv = D_inv[nbr]
            # (X D^{-1} X)_{st, st'} += wi * di_inv * wj where st' = nbr ^ (1<<j)
            for j in range(m_eff):
                st2 = nbr ^ (1 << j)
                P[st][st2] -= wi * di_inv * active[j]
    ok, _, _ = is_psd_exact(P)
    return ok, "exact_pencil"


def build_cut_block_S2_rational(Gamma_A, gammas, w_list):
    """Builds exact rational matrix M = D^{-1} X_{w,gamma} D^{-1} X_{w,gamma},
    similar to S_{A,eps}^2 over Q, with zero square roots."""
    m = len(w_list)
    dim = 1 << m
    D = [
        Gamma_A + sum((gammas[i] for i in range(m) if (st >> i) & 1), ZERO)
        for st in range(dim)
    ]
    D_inv = [ONE / d for d in D]
    X = [[ZERO] * dim for _ in range(dim)]
    for st in range(dim):
        for i in range(m):
            if w_list[i] != ZERO:
                X[st][st ^ (1 << i)] += gammas[i] * w_list[i]
    DX = [[D_inv[i] * X[i][j] for j in range(dim)] for i in range(dim)]
    return mat_mul(DX, DX)


# ============================================================================
# SUITE S1: EXACT FULL-PAULI HETEROGENEOUS-GAMMA CANCELLATION & CUT-BLOCK ISO
# ============================================================================
def suite_s1_full_pauli_heterogeneous():
    # Pauli multiplication table on {0:I, 1:X, 2:Y, 3:Z}:
    # P_a * P_b = phase * P_c where phase in {1, -1, i, -i} encoded as (re, im)
    # Using exact Gaussian-integer tuples (re, im)
    PAULI_MUL = {
        (0, 0): (1, 0, 0), (0, 1): (1, 0, 1), (0, 2): (1, 0, 2), (0, 3): (1, 0, 3),
        (1, 0): (1, 0, 1), (1, 1): (1, 0, 0), (1, 2): (0, 1, 3), (1, 3): (0, -1, 2),
        (2, 0): (1, 0, 2), (2, 1): (0, -1, 3), (2, 2): (1, 0, 0), (2, 3): (0, 1, 1),
        (3, 0): (1, 0, 3), (3, 1): (0, 1, 2), (3, 2): (0, -1, 1), (3, 3): (1, 0, 0),
    }

    def pauli_str_mul(p1, p2):
        re, im = 1, 0
        out = []
        for a, b in zip(p1, p2):
            r, m, c = PAULI_MUL[(a, b)]
            re, im = re * r - im * m, re * m + im * r
            out.append(c)
        return re, im, tuple(out)

    certs = {}
    for label, n, gammas_int, edges in [
        ("n2_het_J3", 2, (1, 2), [(0, 1, 3)]),
        ("n3_het_signed_K3", 3, (1, 2, 3), [(0, 1, 1), (1, 2, -2), (0, 2, 3)]),
    ]:
        gammas = [Fraction(g, 1) for g in gammas_int]
        strings = [p for p in product((0, 1, 2, 3), repeat=n) if any(p)]
        idx = {p: i for i, p in enumerate(strings)}
        N = len(strings)
        # 1. Verify exact heterogeneous Pauli-weight cancellation:
        #    H_diss + (2^n / 4) {Y, .}_0 == diag(Gamma(P))
        #    where L_loc^*(P) = -Gamma(P) P + sum_{j: P_j=I} g_j P^{j:I->X}
        Lmat = [[ZERO] * N for _ in range(N)]
        Jord = [[ZERO] * N for _ in range(N)]
        Gamma_diag = []
        for col, P in enumerate(strings):
            G_P = sum((gammas[j] for j in range(n) if P[j] != 0), ZERO)
            Gamma_diag.append(G_P)
            Lmat[col][col] = -G_P
            for j in range(n):
                if P[j] == 0:
                    Q = P[:j] + (1,) + P[j + 1:]
                    Lmat[idx[Q]][col] += gammas[j]
            # (2^n/4){Y, P}_0 = (1/4) sum_j g_j {X_j, P}_0
            for j in range(n):
                Xj = tuple(1 if k == j else 0 for k in range(n))
                r1, m1, q1 = pauli_str_mul(Xj, P)
                r2, m2, q2 = pauli_str_mul(P, Xj)
                assert q1 == q2 and m1 + m2 == 0
                if r1 + r2 != 0 and any(q1):
                    Jord[idx[q1]][col] += gammas[j] * Fraction(r1 + r2, 4)
        # Check H_inf = -1/2 (L + L^T) + Jord == diag(Gamma_diag)
        for i in range(N):
            for j in range(N):
                entry = Fraction(-1, 2) * (Lmat[i][j] + Lmat[j][i]) + Jord[i][j]
                expected = Gamma_diag[i] if i == j else ZERO
                assert entry == expected, f"Pauli cancellation failed at {i},{j}"

        # 2. Build exact real matrix of i*ad_H on orthonormal Pauli basis:
        #    H = sum_{(u,v,J)} J Z_u Z_v. Since [Z_u Z_v, P] is purely imaginary * Q,
        #    i[Z_u Z_v, P] is purely REAL * Q!
        adH = [[ZERO] * N for _ in range(N)]
        for col, P in enumerate(strings):
            for u, v, Juv in edges:
                Zuv = tuple(3 if k in (u, v) else 0 for k in range(n))
                r1, m1, q1 = pauli_str_mul(Zuv, P)
                r2, m2, q2 = pauli_str_mul(P, Zuv)
                # i*(Zuv*P - P*Zuv) has real part -(m1 - m2), imag part (r1 - r2)
                assert r1 == r2
                coeff = -(m1 - m2)
                if coeff != 0 and any(q1):
                    adH[idx[q1]][col] += Fraction(Juv * coeff, 1)

        # Build exact rational matrix M_full = (1/4) H_inf^{-1} [H_inf, i*adH] H_inf^{-1} [H_inf, i*adH]
        # (similar to S_ent^2!)
        C = [[(Gamma_diag[i] - Gamma_diag[j]) * adH[i][j] for j in range(N)] for i in range(N)]
        HinvC = [[Fraction(1, 2) * C[i][j] / Gamma_diag[i] for j in range(N)] for i in range(N)]
        M_full = mat_mul(HinvC, HinvC)
        tr1_full = mat_trace(M_full)
        M_full2 = mat_mul(M_full, M_full)
        tr2_full = mat_trace(M_full2)

        # Compare against direct sum of cut-blocks S_{A,eps}^2 over all A != empty, eps in {+-1}^A!
        tr1_blocks = ZERO
        tr2_blocks = ZERO
        for mask in range(1, (1 << n) - 1):
            A = [v for v in range(n) if (mask >> v) & 1]
            R = [v for v in range(n) if not ((mask >> v) & 1)]
            GA = sum((gammas[a] for a in A), ZERO)
            gR = [gammas[r] for r in R]
            for eps in product((1, -1), repeat=len(A)):
                emap = {A[k]: eps[k] for k in range(len(A))}
                w = []
                for r in R:
                    s = ZERO
                    for u, v, Juv in edges:
                        if u in emap and v == r:
                            s += Fraction(emap[u] * Juv, 1)
                        elif v in emap and u == r:
                            s += Fraction(emap[v] * Juv, 1)
                    w.append(s)
                Mb = build_cut_block_S2_rational(GA, gR, w)
                tr1_blocks += mat_trace(Mb)
                tr2_blocks += mat_trace(mat_mul(Mb, Mb))
        assert tr1_full == tr1_blocks, f"Tr(S^2) mismatch: {tr1_full} != {tr1_blocks}"
        assert tr2_full == tr2_blocks, f"Tr(S^4) mismatch: {tr2_full} != {tr2_blocks}"
        certs[label] = {
            "dim": N,
            "pauli_weight_cancel": True,
            "tr_S2": str(tr1_full),
            "tr_S4": str(tr2_full),
        }
    return certs


# ============================================================================
# SUITE S2: EXACT COMPLETE 2^m SPIN-PRODUCT SPECTRUM & CONVEX/CONCAVE SANDWICH
# ============================================================================
def suite_s2_spin_product_spectrum_and_sandwich():
    def solve_Fs_interval(GA, gammas, w_list, s_vec, steps=38):
        # Returns exact rational interval [lo, hi] containing the unique root of F_s(lam) = 0
        bound = sum((g * abs(wr) for g, wr in zip(gammas, w_list)), ZERO) / GA + ONE
        lo = ZERO if all(x == 1 for x in s_vec) else -bound
        hi = bound
        sqrt_steps = steps + 18
        for _ in range(steps):
            mid = (lo + hi) / 2
            val_lo = -GA * mid
            val_hi = -GA * mid
            for g, wr, sr in zip(gammas, w_list, s_vec):
                r_lo, r_hi = rational_sqrt_interval(mid * mid / 4 + wr * wr, steps=sqrt_steps)
                if sr == 1:
                    val_lo += g * (r_lo - mid / 2)
                    val_hi += g * (r_hi - mid / 2)
                else:
                    val_lo += g * (-r_hi - mid / 2)
                    val_hi += g * (-r_lo - mid / 2)
            if val_lo > ZERO:
                lo = mid
            elif val_hi < ZERO:
                hi = mid
            else:
                # Root bracketed within sqrt rounding error; tighten safely
                break
        return lo, hi

    def sym_cut_block_pencil(GA, gammas, w_list, mu):
        # Returns exact rational symmetric matrix P = mu*D - X D^{-1} X (PSD iff S^2 <= mu I)
        m = len(w_list)
        dim = 1 << m
        D = [
            GA + sum((gammas[i] for i in range(m) if (st >> i) & 1), ZERO)
            for st in range(dim)
        ]
        D_inv = [ONE / d for d in D]
        P = [[ZERO] * dim for _ in range(dim)]
        for st in range(dim):
            P[st][st] += mu * D[st]
            for i in range(m):
                wi = gammas[i] * w_list[i]
                if wi == ZERO:
                    continue
                nbr = st ^ (1 << i)
                di_inv = D_inv[nbr]
                for j in range(m):
                    wj = gammas[j] * w_list[j]
                    if wj == ZERO:
                        continue
                    st2 = nbr ^ (1 << j)
                    P[st][st2] -= wi * di_inv * wj
        return P

    results = {}
    test_blocks = [
        ("het_3q", Fraction(1, 1), [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)],
         [Fraction(2, 1), Fraction(-1, 1), Fraction(3, 1)]),
        ("het_zero_w", Fraction(2, 1), [Fraction(1, 1), Fraction(3, 1), Fraction(2, 1)],
         [Fraction(0, 1), Fraction(2, 1), Fraction(-1, 1)]),
    ]
    for name, GA, gs, ws in test_blocks:
        M = build_cut_block_S2_rational(GA, gs, ws)
        tr_mat = mat_trace(M)
        # Compute exact spin-product root intervals for all 2^m sign vectors s in {+-1}^m
        sq_lo_sum = ZERO
        sq_hi_sum = ZERO
        lam_plus_int = None
        for s_vec in product((-1, 1), repeat=len(ws)):
            lo, hi = solve_Fs_interval(GA, gs, ws, s_vec, steps=42)
            # Squared interval [sq_lo, sq_hi]
            if lo <= ZERO <= hi:
                sq_lo = ZERO
                sq_hi = max(lo * lo, hi * hi)
            else:
                sq_lo = min(lo * lo, hi * hi)
                sq_hi = max(lo * lo, hi * hi)
            sq_lo_sum += sq_lo
            sq_hi_sum += sq_hi
            if all(x == 1 for x in s_vec):
                lam_plus_int = (lo, hi)
        # Certify exact trace match: sq_lo_sum <= Tr(S^2) <= sq_hi_sum!
        assert sq_lo_sum <= tr_mat <= sq_hi_sum
        assert sq_hi_sum - sq_lo_sum < Fraction(1, 10**6)
        # Certify exact convex/concave two-sided sandwich in exact Q:
        active = [(g, abs(w)) for g, w in zip(gs, ws) if w != ZERO]
        G_eff = sum((g for g, _ in active), ZERO)
        W1g = sum((g * w for g, w in active), ZERO)
        W2g = sum((g * w * w for g, w in active), ZERO)
        lb_sq = (W1g * W1g) / (GA * (GA + G_eff))
        ub_sq = (G_eff * W2g) / (GA * (GA + G_eff))
        lp_lo, lp_hi = lam_plus_int
        assert lb_sq <= lp_lo * lp_lo <= lp_hi * lp_hi <= ub_sq
        # Certify exact rational PSD pencil at upper bound ub_sq and strictly above lp_hi^2,
        # and indefinite below lp_lo^2!
        assert is_psd_exact(sym_cut_block_pencil(GA, gs, ws, ub_sq))[0]
        assert is_psd_exact(sym_cut_block_pencil(GA, gs, ws, lp_hi * lp_hi))[0]
        assert not is_psd_exact(sym_cut_block_pencil(GA, gs, ws, lp_lo * lp_lo))[0]
        results[name] = {
            "tr_S2_exact": str(tr_mat),
            "sandwich_lb_sq": str(lb_sq),
            "sandwich_ub_sq": str(ub_sq),
            "pencil_certified": True,
        }
    return results


# ============================================================================
# SUITE S3: ORTHOGONAL STAR-FLOOR SATURATION & FERRO BIPARTITE CEILING (ALL CUTS)
# ============================================================================
def cert_all_cuts_graph(n, J_int, target_mu, witness_A, witness_eps):
    """Exact Q all-cut-block certificate for graph (n, J_int):
    1. Proves lambda_max(S_{A,eps})^2 <= target_mu for EVERY cut A != empty, V and EVERY eps.
    2. Proves exact attainment lambda_max(S_{witness_A, witness_eps})^2 == target_mu
       (exact uniform active weight formula).
    """
    n_cuts = 0
    methods = {}
    for mask in range(1, (1 << n) - 1):
        A = [v for v in range(n) if (mask >> v) & 1]
        R = [v for v in range(n) if not ((mask >> v) & 1)]
        p = len(A)
        for bits in product((1, -1), repeat=p - 1):
            eps = (1,) + bits
            w = [sum(J_int[r][A[k]] * eps[k] for k in range(p)) for r in R]
            ok, mname = cert_cut_block_upper_bound_exact(p, w, target_mu)
            assert ok, f"Upper bound failed at A={A}, eps={eps}, w={w}, target={target_mu}"
            methods[mname] = methods.get(mname, 0) + 1
            n_cuts += 1
    # Check exact witness attainment:
    R_w = [v for v in range(n) if v not in witness_A]
    p_w = len(witness_A)
    w_w = [abs(sum(J_int[r][witness_A[k]] * witness_eps[k] for k in range(p_w))) for r in R_w]
    act_w = [x for x in w_w if x != 0]
    assert len(set(act_w)) == 1, f"Witness not uniform: {act_w}"
    m_w = len(act_w)
    w0 = act_w[0]
    attained = Fraction(m_w * m_w * w0 * w0, p_w * (p_w + m_w))
    assert attained == target_mu, f"Witness {attained} != {target_mu}"
    return {"cuts_checked": n_cuts, "target_mu": str(target_mu), "methods": methods}


def suite_s3_orthogonal_and_bipartite_families():
    certs = {}

    # 1. Q3 0-flux vs Q3 pi-flux (n=8, all 254 cuts)
    Q3_0 = [[0] * 8 for _ in range(8)]
    Q3_pi = [[0] * 8 for _ in range(8)]
    for v in range(8):
        x, y, z = (v >> 2) & 1, (v >> 1) & 1, v & 1
        if x == 0:
            Q3_0[v][v ^ 4] = Q3_0[v ^ 4][v] = 1
            Q3_pi[v][v ^ 4] = Q3_pi[v ^ 4][v] = 1
        if y == 0:
            Q3_0[v][v ^ 2] = Q3_0[v ^ 2][v] = 1
            s = -1 if x == 1 else 1
            Q3_pi[v][v ^ 2] = Q3_pi[v ^ 2][v] = s
        if z == 0:
            Q3_0[v][v ^ 1] = Q3_0[v ^ 1][v] = 1
            s = -1 if (x ^ y) == 1 else 1
            Q3_pi[v][v ^ 1] = Q3_pi[v ^ 1][v] = s
    # Verify exact Jordan-Wigner Clifford identity (A_{Q3^pi})^2 == 3 * I_8!
    Q3_pi_sq = mat_mul([[Fraction(c) for c in row] for row in Q3_pi],
                       [[Fraction(c) for c in row] for row in Q3_pi])
    for i in range(8):
        for j in range(8):
            assert Q3_pi_sq[i][j] == (Fraction(3, 1) if i == j else ZERO)
    certs["Q3_0flux"] = cert_all_cuts_graph(8, Q3_0, Fraction(9, 2), (0, 3, 5, 6), (1, 1, 1, 1))
    certs["Q3_piflux"] = cert_all_cuts_graph(8, Q3_pi, Fraction(9, 4), (0,), (1,))

    # 2. Hadamard K_{4,4}^{H_4} vs Ferro K_{4,4}^+ (n=8)
    H4 = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    J_H4 = [[0] * 8 for _ in range(8)]
    J_K44 = [[0] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            J_H4[i][4 + j] = J_H4[4 + j][i] = H4[i][j]
            J_K44[i][4 + j] = J_K44[4 + j][i] = 1
    J_H4_sq = mat_mul([[Fraction(c) for c in row] for row in J_H4],
                      [[Fraction(c) for c in row] for row in J_H4])
    for i in range(8):
        for j in range(8):
            assert J_H4_sq[i][j] == (Fraction(4, 1) if i == j else ZERO)
    certs["K44_ferro"] = cert_all_cuts_graph(8, J_K44, Fraction(8, 1), (0, 1, 2, 3), (1, 1, 1, 1))
    certs["K44_Hadamard"] = cert_all_cuts_graph(8, J_H4, Fraction(16, 5), (0,), (1,))

    # 3. Paley K_5 (n=5), Symmetric Conference K_6 (n=6), Paley K_9 (n=9)
    C5_edges = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
    J_P5 = [[0] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(i + 1, 5):
            s = 1 if (i, j) in C5_edges else -1
            J_P5[i][j] = J_P5[j][i] = s
    J_P5_sq = mat_mul([[Fraction(c) for c in row] for row in J_P5],
                      [[Fraction(c) for c in row] for row in J_P5])
    for i in range(5):
        for j in range(5):
            assert J_P5_sq[i][j] == (Fraction(4, 1) if i == j else Fraction(-1, 1))
    certs["Paley_K5"] = cert_all_cuts_graph(5, J_P5, Fraction(16, 5), (0,), (1,))

    C6 = [
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, -1, -1, 1],
        [1, 1, 0, 1, -1, -1],
        [1, -1, 1, 0, 1, -1],
        [1, -1, -1, 1, 0, 1],
        [1, 1, -1, -1, 1, 0],
    ]
    C6_sq = mat_mul([[Fraction(c) for c in row] for row in C6],
                    [[Fraction(c) for c in row] for row in C6])
    for i in range(6):
        for j in range(6):
            assert C6_sq[i][j] == (Fraction(5, 1) if i == j else ZERO)
    certs["Conference_K6"] = cert_all_cuts_graph(6, C6, Fraction(25, 6), (0,), (1,))

    elems9 = [(a, b) for a in range(3) for b in range(3)]
    J_P9 = [[0] * 9 for _ in range(9)]
    for i in range(9):
        for j in range(i + 1, 9):
            da = (elems9[i][0] - elems9[j][0]) % 3
            db = (elems9[i][1] - elems9[j][1]) % 3
            s = 1 if (da == 0 or db == 0) else -1
            J_P9[i][j] = J_P9[j][i] = s
    J_P9_sq = mat_mul([[Fraction(c) for c in row] for row in J_P9],
                      [[Fraction(c) for c in row] for row in J_P9])
    for i in range(9):
        for j in range(9):
            assert J_P9_sq[i][j] == (Fraction(8, 1) if i == j else Fraction(-1, 1))
    certs["Paley_K9"] = cert_all_cuts_graph(9, J_P9, Fraction(64, 9), (0,), (1,))

    return certs


# ============================================================================
# SUITE S4: EXACT K_{a,b} AND K_{2,m}^{(k)} FRUSTRATION PHASE TRANSITION
# ============================================================================
def suite_s4_kab_and_k2m_transition():
    certs = {}
    # 1. Exact K_{2,3}^+ and K_{3,4}^+ all-cuts certification
    for a, b in [(2, 3), (3, 4)]:
        n = a + b
        J = [[0] * n for _ in range(n)]
        for i in range(a):
            for j in range(b):
                J[i][a + j] = J[a + j][i] = 1
        target = Fraction(a * b * b, a + b)
        certs[f"K_{a}_{b}_ferro"] = cert_all_cuts_graph(
            n, J, target, tuple(range(a)), tuple([1] * a)
        )

    # 2. Exact K_{2,m}^{(k)} all-cuts certification for m = 2, 3, 4, 5 and all k <= m//2
    for m in (2, 3, 4, 5):
        n = 2 + m
        for k in range(m // 2 + 1):
            J = [[0] * n for _ in range(n)]
            for j in range(m):
                J[0][2 + j] = J[2 + j][0] = 1
                s = -1 if j < k else 1
                J[1][2 + j] = J[2 + j][1] = s
            r = m - k
            star_mu = Fraction(m * m, m + 1)
            ghz_mu = Fraction(2 * r * r, r + 2)
            if ghz_mu >= star_mu:
                target = ghz_mu
                witA, wite = (0, 1), (1, 1)
                phase = "GHZ"
            else:
                target = star_mu
                witA, wite = (0,), (1,)
                phase = "STAR"
            res = cert_all_cuts_graph(n, J, target, witA, wite)
            res["phase"] = phase
            certs[f"K2_{m}_k{k}"] = res
    return certs


# ============================================================================
# SUITE S5: EXACT FINITE-OMEGA POSITIVITY THRESHOLDS & SCALE REVERSAL
# ============================================================================
def suite_s5_finite_omega_thresholds():
    def build_finite_omega_pencil(p, w_list, Om):
        """Exact rational matrix P = D^2 + Om * X_w (PSD iff Curv(L_Om^*)|_{A,eps} >= 0!).
        Proof: D + Om D^{-1/2} X_w D^{-1/2} = D^{-1/2} (D^2 + Om X_w) D^{-1/2} >= 0
               iff D^2 + Om X_w >= 0! ZERO SQUARE ROOTS!!"""
        m = len(w_list)
        dim = 1 << m
        P = [[ZERO] * dim for _ in range(dim)]
        for st in range(dim):
            d = Fraction(p + bin(st).count("1"), 1)
            P[st][st] = d * d
            for i in range(m):
                if w_list[i] != 0:
                    P[st][st ^ (1 << i)] += Om * Fraction(w_list[i], 1)
        return P

    certs = {}
    # 1. K_2 (star S_1): exact Omega_c = 2 (D^2 + 2 X is PSD rank 1; Om = 2 + 1/1000 fails)
    ok_at_2, rank_2, _ = is_psd_exact(build_finite_omega_pencil(1, [1], Fraction(2, 1)))
    ok_above_2, _, _ = is_psd_exact(build_finite_omega_pencil(1, [1], Fraction(2001, 1000)))
    assert ok_at_2 and rank_2 == 1 and not ok_above_2
    certs["K2_exact_Omega_c_2"] = {"psd_at_2": True, "rank_at_2": rank_2, "fails_2.001": True}

    # 2. Star S_2 (P_3): exact Omega_c = 3/sqrt(5) -> Omega_c^2 = 9/5 = 1.8 (1.3416407865...)
    # Certify PSD at Om = 13416/10000 (since (13416/10000)^2 < 9/5) and fail at 13417/10000!
    ok_s2_lo, _, _ = is_psd_exact(build_finite_omega_pencil(1, [1, 1], Fraction(13416, 10000)))
    ok_s2_hi, _, _ = is_psd_exact(build_finite_omega_pencil(1, [1, 1], Fraction(13417, 10000)))
    assert ok_s2_lo and not ok_s2_hi
    certs["S2_Omega_c_3_over_sqrt5"] = {"psd_1.3416": True, "fails_1.3417": True}

    # 3. Exact Scale Reversal on C_4 = K_{2,2}^+:
    #    - Star cut A={0} (p=1, w=(1,1)): Omega_c(Star) = 3/sqrt(5) ~ 1.34164
    #    - GHZ cut A={0,2} (p=2, w=(2,2)): Omega_c(GHZ) = 3*sqrt(2/5) = sqrt(18/5) ~ 1.89737!
    #    Certify that at Om = 3/2 = 1.5: Star cut is ALREADY NEGATIVE while GHZ cut is STRICTLY PD!
    #    (Whereas at large |Om|, GHZ slope sqrt(2) > Star slope 2/sqrt(3)!)
    ok_star_15, _, _ = is_psd_exact(build_finite_omega_pencil(1, [1, 1], Fraction(3, 2)))
    ok_ghz_15 = is_pd_exact(build_finite_omega_pencil(2, [2, 2], Fraction(3, 2)))
    assert (not ok_star_15) and ok_ghz_15
    certs["C4_scale_reversal_at_Om_3_2"] = {
        "star_negative_at_1.5": True,
        "ghz_strictly_pd_at_1.5": True,
    }

    # 4. Exact Scale Reversal on K_{3,3}^+ (d=3):
    #    - Star cut (p=1, w=(1,1,1)): fails at Om = 11/10 = 1.1 (Omega_c ~ 1.0759)
    #    - GHZ cut (p=3, w=(3,3,3)): strictly PD at Om = 9/5 = 1.8 (Omega_c ~ 1.8635)!
    ok_s3_11, _, _ = is_psd_exact(build_finite_omega_pencil(1, [1, 1, 1], Fraction(11, 10)))
    ok_g3_18 = is_pd_exact(build_finite_omega_pencil(3, [3, 3, 3], Fraction(9, 5)))
    assert (not ok_s3_11) and ok_g3_18
    certs["K33_scale_reversal"] = {
        "star_negative_at_1.1": True,
        "ghz_strictly_pd_at_1.8": True,
    }
    return certs


# ============================================================================
# SUITE S6: STRICT SELF-AST AUDIT (ZERO FLOATS, ZERO FLOAT IMPORTS)
# ============================================================================
def suite_s6_ast_audit():
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_imports = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal", "torch", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id == "float":
            if not (isinstance(getattr(node, "ctx", None), ast.Load) and node.lineno > 0 and "isinstance(node.value, float)" in src.splitlines()[node.lineno - 1]):
                raise AssertionError(f"Forbidden float name at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_imports:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_imports:
                raise AssertionError(f"Forbidden from-import: {node.module}")
    return {"ast_status": "ZERO_FLOAT_AST_CLEAN"}


def main():
    report = {
        "record_id": "ARR-2026-673TF4ED8A9Z3TRY",
        "S1_full_pauli_heterogeneous": suite_s1_full_pauli_heterogeneous(),
        "S2_spin_product_spectrum_sandwich": suite_s2_spin_product_spectrum_and_sandwich(),
        "S3_orthogonal_and_bipartite_families": suite_s3_orthogonal_and_bipartite_families(),
        "S4_kab_and_k2m_transition": suite_s4_kab_and_k2m_transition(),
        "S5_finite_omega_thresholds": suite_s5_finite_omega_thresholds(),
        "S6_ast_audit": suite_s6_ast_audit(),
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    master_sha256 = hashlib.sha256(canonical).hexdigest()
    report["master_sha256"] = master_sha256
    print(json.dumps(report, indent=2, sort_keys=True))
    print(f"MASTER_SHA256={master_sha256}")
    print("ALL_6_SUITES_ZERO_FLOAT_AST_CLEAN=PASS")


if __name__ == "__main__":
    main()
