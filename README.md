# Uniform-p exclusion of ±p^(2p+3) from integer group determinants of C_{p²} ⋊ C_p (Lean 4)

This repository contains a standalone Lean 4.35.0 proof resolving the Section 8 open question of Chatchawan Panraksa, *Integer group determinants for the metacyclic group $C_{p^2} \rtimes C_p$* ([`arXiv:2611.38870`](https://arxiv.org/abs/2611.38870), November 2026) uniformly for every prime $p \ge 5$, together with the divisibility threshold of Theorem A(c) for every odd prime $p$.

Lean 4 verifies all six compared theorems without `sorry`, without `native_decide`, and using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical context

For an odd prime $p$, let $G_p = C_{p^2} \rtimes C_p = \langle x, y \mid x^{p^2} = y^p = 1,\, y x y^{-1} = x^{1 + p}\rangle$ be the nonabelian metacyclic group of order $p^3$ and exponent $p^2$. To every function $F : G_p \to \mathbb{Z}$ corresponds the integral group matrix $(F(g h^{-1}))_{g, h \in G_p}$ and its integer group determinant $D_{G_p}(F) = \det (F(g h^{-1}))$.

- **Formanek and Sibley (1991)** ([*Proc. Amer. Math. Soc.* 112(3), 649-656](https://doi.org/10.1090/S0002-9939-1991-1062831-1)) proved that the group determinant determines a finite group up to isomorphism; **Pinner and Smyth (2020)** ([*Ramanujan J.* 51(2), 421-453](https://doi.org/10.1007/s11139-018-0092-x)), **Mossinghoff and Pinner (2026)** ([`arXiv:2609.21224`](https://arxiv.org/abs/2609.21224)), and **Panraksa (2026)** ([`arXiv:2610.15262`](https://arxiv.org/abs/2610.15262)) studied the set of integer group determinants for small groups and $p$-groups.
- **Panraksa (November 2026)** ([`arXiv:2611.38870`](https://arxiv.org/abs/2611.38870)) proved that every group determinant of $G_p$ divisible by $p$ is divisible by $p^{2p + 3}$ (Theorem A(c)), showed that $3^9$ occurs for $p = 3$ (Theorem B(b)) whereas $5^{13}$ does not occur for $p = 5$ (Theorem C(b)), and asked in Section 8 (*Further questions*) whether $p^{2p + 3}$ occurs as an integer group determinant of $G_p$ for primes $p \ge 7$.

This formalization proves Theorem A(c) for every odd prime $p$ and settles the Section 8 question negatively for **every** prime $p \ge 5$ uniformly (ruling out both $+p^{2p + 3}$ and $-p^{2p + 3}$), working in $\mathbb{Q}(\zeta_{p^2})$ for the Frobenius block-diagonalization and inside the $p$-th cyclotomic ring of integers $\mathcal{O} = \mathbb{Z}[\omega]$ with uniformizer $\pi = 1 - \omega$ (with no $p$-adic completions).

## Compared theorems

`comparator.json` verifies six public theorems in `Challenge.lean` against `Solution.lean`.

1. `MetacyclicGroupDeterminants.dvd_pow_two_mul_add_three_of_dvd_groupDet`. For every odd prime `p` and every `F : MetacyclicGroup p → ℤ`, `p ∣ groupDet F → p^(2*p + 3) ∣ groupDet F` (Panraksa Theorem A(c)).
2. `MetacyclicGroupDeterminants.groupDet_ne_sign_mul_pow_two_mul_add_three`. For every prime `p ≥ 5`, every `F : MetacyclicGroup p → ℤ`, and `sign ∈ {1, -1}`, `groupDet F ≠ sign * p^(2*p + 3)`.
3. `MetacyclicGroupDeterminants.not_isGroupDeterminant_pow_two_mul_add_three`. For every prime `p ≥ 5`, `¬ IsGroupDeterminant p ((p : ℤ)^(2*p + 3))`.
4. `MetacyclicGroupDeterminants.not_isGroupDeterminant_neg_pow_two_mul_add_three`. For every prime `p ≥ 5`, `¬ IsGroupDeterminant p (-((p : ℤ)^(2*p + 3)))`.
5. `MetacyclicGroupDeterminants.metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved`. Wrapper proving `MetacyclicGroupDeterminantMinimalPrimePowerExcluded`.
6. `MetacyclicGroupDeterminants.metacyclicGroupDeterminantDivisibilityThreshold_proved`. Wrapper proving `MetacyclicGroupDeterminantDivisibilityThreshold`.

## Repository layout

| File | Role |
|---|---|
| `Challenge.lean` | Minimal Mathlib-only definitions and `sorry`-stubbed statements of the 6 compared theorems |
| `MetacyclicGroupDeterminants/ChallengeDefs.lean` | Byte-identical core definitions (`MetacyclicGroup`, `instGroup`, `groupMatrix`, `groupDet`, `IsGroupDeterminant`) shared with `Solution` (zero `sorry`) |
| `MetacyclicGroupDeterminants/Defs.lean` | Order and generator presentation proofs (`card_eq`, `orderOf_genX`, `orderOf_genY`, `genY_mul_genX_mul_genY_inv`), `zmodSqEquiv`, `abelianSum`, `aug`, and `thetaVal` |
| `MetacyclicGroupDeterminants/FrobeniusFactorization.lean` | Projective lines `LineP p`, character values `charLineVal`, degree-`p` representation `degPRep`, `deltaVal`, character orthogonality `p_sq_mul_thetaVal_eq`, and explicit partial Fourier Frobenius factorization `frobenius_factorization` |
| `MetacyclicGroupDeterminants/NewtonTraceCongruence.lean` | `π`-arithmetic in `CycInt p = ℤ[ω]`, crossed-product order `InLambda`, normalized trace `normTrace`, matrix Newton identities, Newton-recursion pairing congruence `p_sq_dvd_det_sub_normTrace_pow`, and cyclic-orbit lift congruence `piElem_pow_prime_dvd_deltaVal_sub` |
| `MetacyclicGroupDeterminants/WolstenholmeGaloisLog.lean` | Wolstenholme's theorem `wolstenholme_choose_two_mul`, exact `π^n` trace formulas, `p_pow_four_dvd_trace_piElem_sq_mul_pow`, exact Kronecker CM-unit trace vanishing `trace_piElem_mul_unit_pow_eq_zero`, and boundary unit-shift theorem `p_dvd_of_piElem_pow_prime_dvd_unit_shift` |
| `MetacyclicGroupDeterminants/MainTheorems.lean` | Proofs and exports of all 6 compared theorems |
| `Solution.lean` | Entry module re-exporting `MetacyclicGroupDeterminants` |
| `PROOF.md` | Mathematical proof overview linked to Lean declarations |

## Verification

Build the challenge and solution targets and run Palomar Comparator (Lean `v4.35.0`):

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For multi-kernel verification (Lean's kernel plus `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`), run:

```bash
lake comparator --paranoid --config comparator.json
```

If `bubblewrap` user namespaces are unavailable in your environment, pass `--inadvisably-no-sandbox`.

## License

MIT. See [`LICENSE`](LICENSE).
