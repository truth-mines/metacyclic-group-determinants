module

public import MetacyclicGroupDeterminants.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic

/-!
# Frobenius Factorization and Character Orthogonality for `C_{p^2} ⋊ C_p`

Working over the `p`-th cyclotomic ring `CycInt p = 𝓞 (CyclotomicField p ℚ)` and its extension
`CyclotomicField (p^2) ℚ`, we define:
* the `p + 1` projective lines `LineP p` in `ZMod p × ZMod p` and the character values
  `charLineVal F line : CycInt p`,
* the explicit `p × p` matrices `matT`, `matU` over `CycInt p`, the degree-`p` representation
  `degPRep F`, and its determinant `deltaVal F : CycInt p`.

We prove:
* `p_sq_mul_thetaVal_eq`: character orthogonality
  `(p : ℤ)^2 * thetaVal F = (aug F)^p + ∑ line : LineP p, Algebra.trace ℤ (CycInt p) ((charLineVal F line)^p)`.
* `frobenius_factorization`: the Frobenius factorization in `ℤ`
  `groupDet F = aug F * (∏ line : LineP p, Algebra.norm ℤ (charLineVal F line)) * (Algebra.norm ℤ (deltaVal F))^p`,
  proved directly by an explicit `p^3 × p^3` partial Fourier basis change over
  `CyclotomicField (p^2) ℚ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MetacyclicGroupDeterminants

open scoped BigOperators NumberField
open Polynomial

/-- The `p`-th cyclotomic field `ℚ(ω)`. -/
abbrev CycField (p : ℕ) := CyclotomicField p ℚ

/-- The ring of integers `ℤ[ω]` of `ℚ(ω)`. -/
abbrev CycInt (p : ℕ) := 𝓞 (CycField p)

/-- The `p^2`-th cyclotomic field `ℚ(ζ)`. -/
abbrev CycSqField (p : ℕ) := CyclotomicField (p ^ 2) ℚ

instance instIsCyclotomicCycField (p : ℕ) [NeZero p] :
    IsCyclotomicExtension {p} ℚ (CycField p) := by
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.2 (NeZero.ne p)⟩
  exact CyclotomicField.isCyclotomicExtension p ℚ

instance instIsCyclotomicCycSqField (p : ℕ) [NeZero p] :
    IsCyclotomicExtension {p ^ 2} ℚ (CycSqField p) := by
  have : NeZero ((p ^ 2 : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero 2 (NeZero.ne p))⟩
  exact CyclotomicField.isCyclotomicExtension (p ^ 2) ℚ

instance instIsGaloisCycField (p : ℕ) [NeZero p] : IsGalois ℚ (CycField p) :=
  IsCyclotomicExtension.isGalois {p} ℚ (CycField p)

instance instIsGaloisCycSqField (p : ℕ) [NeZero p] : IsGalois ℚ (CycSqField p) :=
  IsCyclotomicExtension.isGalois {p ^ 2} ℚ (CycSqField p)

/-- Primitive `p`-th root of unity in `CycField p`. -/
noncomputable def omegaField (p : ℕ) [NeZero p] : CycField p :=
  IsCyclotomicExtension.zeta p ℚ (CycField p)

theorem omegaField_isPrimitiveRoot (p : ℕ) [NeZero p] :
    IsPrimitiveRoot (omegaField p) p :=
  IsCyclotomicExtension.zeta_spec p ℚ (CycField p)

/-- Primitive `p`-th root of unity in `CycInt p`. -/
noncomputable def omega (p : ℕ) [NeZero p] : CycInt p :=
  (omegaField_isPrimitiveRoot p).toInteger

@[simp] theorem omega_coe (p : ℕ) [NeZero p] :
    (omega p : CycField p) = omegaField p := rfl

theorem omega_isPrimitiveRoot (p : ℕ) [NeZero p] :
    IsPrimitiveRoot (omega p) p :=
  (omegaField_isPrimitiveRoot p).toInteger_isPrimitiveRoot

theorem omega_pow_prime (p : ℕ) [NeZero p] : omega p ^ p = 1 :=
  (omega_isPrimitiveRoot p).pow_eq_one

/-- The uniformizer `π = 1 - ω ∈ CycInt p` above `p`. -/
noncomputable def piElem (p : ℕ) [NeZero p] : CycInt p :=
  1 - omega p

/-- Primitive `p^2`-th root of unity in `CycSqField p`. -/
noncomputable def zetaSq (p : ℕ) [NeZero p] : CycSqField p :=
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  IsCyclotomicExtension.zeta (p ^ 2) ℚ (CycSqField p)

theorem zetaSq_isPrimitiveRoot (p : ℕ) [NeZero p] :
    IsPrimitiveRoot (zetaSq p) (p ^ 2) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  exact IsCyclotomicExtension.zeta_spec (p ^ 2) ℚ (CycSqField p)

theorem zetaSq_pow_prime_isPrimitiveRoot (p : ℕ) [NeZero p] :
    IsPrimitiveRoot (zetaSq p ^ p) p := by
  have hpPos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hpNe : p ≠ 0 := NeZero.ne p
  have hsq : p ^ 2 = p * p := pow_two p
  have hprim : IsPrimitiveRoot (zetaSq p) (p * p) := by
    simpa [hsq] using zetaSq_isPrimitiveRoot p
  have hpow := hprim.pow_of_dvd hpNe (dvd_mul_right p p)
  rwa [Nat.mul_div_cancel _ hpPos] at hpow

/-- Helper: `r ^ (a + b).val = r ^ a.val * r ^ b.val` whenever `r ^ n = 1`. -/
theorem pow_zmod_add {R : Type*} [CommMonoid R] {n : ℕ} [NeZero n] {r : R} (hr : r ^ n = 1)
    (a b : ZMod n) : r ^ (a + b).val = r ^ a.val * r ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have hmod : (a.val + b.val) % n + n * ((a.val + b.val) / n) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) n
  conv_rhs => rw [← hmod, pow_add, pow_mul, hr, one_pow, mul_one]

/-- Helper: `r ^ (a * b).val = (r ^ a.val) ^ b.val` whenever `r ^ n = 1`. -/
theorem pow_zmod_mul {R : Type*} [CommMonoid R] {n : ℕ} [NeZero n] {r : R} (hr : r ^ n = 1)
    (a b : ZMod n) : r ^ (a * b).val = (r ^ a.val) ^ b.val := by
  rw [← pow_mul, ZMod.val_mul]
  have hmod : (a.val * b.val) % n + n * ((a.val * b.val) / n) = a.val * b.val :=
    Nat.mod_add_div (a.val * b.val) n
  conv_rhs => rw [← hmod, pow_add, pow_mul, hr, one_pow, mul_one]

/-- Helper: `r ^ (m : ZMod n).val = r ^ m` whenever `r ^ n = 1`. -/
theorem pow_zmod_natCast {R : Type*} [CommMonoid R] {n : ℕ} [NeZero n] {r : R} (hr : r ^ n = 1)
    (m : ℕ) : r ^ (m : ZMod n).val = r ^ m := by
  rw [ZMod.val_natCast]
  have hmod : m % n + n * (m / n) = m := Nat.mod_add_div m n
  conv_rhs => rw [← hmod, pow_add, pow_mul, hr, one_pow, mul_one]

/-- Helper: `r ^ (-a).val * r ^ a.val = 1` whenever `r ^ n = 1`. -/
theorem pow_zmod_neg_mul {R : Type*} [CommMonoid R] {n : ℕ} [NeZero n] {r : R} (hr : r ^ n = 1)
    (a : ZMod n) : r ^ (-a).val * r ^ a.val = 1 := by
  rw [← pow_zmod_add hr, neg_add_cancel, ZMod.val_zero, pow_zero]

/-- Orthogonality of a primitive `n`-th root of unity summed over `ZMod n`. -/
theorem sum_pow_zmod_mul_eq {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    {r : R} (hr : IsPrimitiveRoot r n) (k : ZMod n) :
    ∑ a : ZMod n, r ^ (a * k).val = if k = 0 then (n : R) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    have hpowNe : r ^ k.val ≠ 1 := by
      intro heq
      have hdvd : n ∣ k.val := hr.dvd_of_pow_eq_one k.val heq
      have hkPos : 0 < k.val := Nat.pos_of_ne_zero fun hz => hk ((ZMod.val_eq_zero k).1 hz)
      exact absurd (Nat.le_of_dvd hkPos hdvd) (not_le_of_gt k.val_lt)
    have hshift :
        r ^ k.val * (∑ a : ZMod n, r ^ (a * k).val) = ∑ a : ZMod n, r ^ (a * k).val := by
      rw [Finset.mul_sum]
      calc
        ∑ a : ZMod n, r ^ k.val * r ^ (a * k).val
            = ∑ a : ZMod n, r ^ ((a + 1) * k).val := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [add_mul, one_mul, pow_zmod_add hr.pow_eq_one, mul_comm]
        _ = ∑ a : ZMod n, r ^ (a * k).val :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun a => r ^ (a * k).val)
    have hmulZero : (r ^ k.val - 1) * (∑ a : ZMod n, r ^ (a * k).val) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.1 hmulZero).resolve_left (sub_ne_zero.2 hpowNe)

/-- The `p + 1` projective lines through the origin in `ZMod p × ZMod p`. -/
inductive LineP (p : ℕ) : Type
  | inf : LineP p
  | affine (slope : ZMod p) : LineP p
  deriving DecidableEq

namespace LineP

/-- Equivalence `LineP p ≃ Option (ZMod p)`. -/
def toOptionEquiv (p : ℕ) : LineP p ≃ Option (ZMod p) where
  toFun
    | inf => none
    | affine slope => some slope
  invFun
    | none => inf
    | some slope => affine slope
  left_inv line := by cases line <;> rfl
  right_inv opt := by cases opt <;> rfl

instance instFintype (p : ℕ) [NeZero p] : Fintype (LineP p) :=
  Fintype.ofEquiv (Option (ZMod p)) (toOptionEquiv p).symm

theorem card_eq (p : ℕ) [NeZero p] : Fintype.card (LineP p) = p + 1 := by
  rw [Fintype.card_congr (toOptionEquiv p), Fintype.card_option, ZMod.card]

/-- Representative direction vector of a projective line in `ZMod p × ZMod p`. -/
def vec {p : ℕ} : LineP p → ZMod p × ZMod p
  | inf => (1, 0)
  | affine slope => (slope, 1)

/-- Bijection between `LineP p × (ZMod p)ˣ` and nonzero pairs in `ZMod p × ZMod p`. -/
noncomputable def prodUnitsEquivNonzero (p : ℕ) [Fact p.Prime] :
    LineP p × (ZMod p)ˣ ≃ { pair : ZMod p × ZMod p // pair ≠ (0, 0) } where
  toFun item :=
    ⟨((item.2 : ZMod p) * item.1.vec.1, (item.2 : ZMod p) * item.1.vec.2), by
      cases hline : item.1 with
      | inf =>
          simp only [vec, mul_one, mul_zero, ne_eq, Prod.mk.injEq, not_and]
          intro hzero
          exact absurd hzero item.2.ne_zero
      | affine slope =>
          simp only [vec, mul_one, ne_eq, Prod.mk.injEq, not_and]
          intro _ hzero
          exact absurd hzero item.2.ne_zero⟩
  invFun nz :=
    if hsnd : nz.1.2 = 0 then
      (inf, Units.mk0 nz.1.1 (fun hfst => nz.2 (Prod.ext hfst hsnd)))
    else
      (affine (nz.1.1 * nz.1.2⁻¹), Units.mk0 nz.1.2 hsnd)
  left_inv item := by
    rcases item with ⟨line, unit⟩
    cases line with
    | inf =>
        dsimp only [vec]
        split_ifs with hsnd
        · exact Prod.ext rfl (Units.ext (by simp))
        · exact absurd (mul_zero (unit : ZMod p)) hsnd
    | affine slope =>
        dsimp only [vec]
        have hne : (unit : ZMod p) ≠ 0 := unit.ne_zero
        split_ifs with hsnd
        · rw [mul_one] at hsnd
          exact absurd hsnd hne
        · refine Prod.ext (congrArg affine ?_) (Units.ext (by simp))
          rw [mul_one, mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  right_inv nz := by
    rcases nz with ⟨⟨fst, snd⟩, hne⟩
    dsimp only
    by_cases hsnd : snd = 0
    · simp [hsnd, vec]
    · simp only [hsnd, ↓reduceDIte, Subtype.mk.injEq, vec, Units.val_mk0, mul_one]
      exact Prod.ext (by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hsnd, mul_one]) rfl

end LineP

/-- Value of the linear character `(u, v)` on the abelianization of `F`. -/
noncomputable def charVal {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ)
    (u v : ZMod p) : CycInt p :=
  ∑ i : ZMod p, ∑ j : ZMod p, (abelianSum F i j : CycInt p) * omega p ^ (u * i + v * j).val

/-- Value of the representative character on projective line `line`. -/
noncomputable def charLineVal {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ)
    (line : LineP p) : CycInt p :=
  charVal F line.vec.1 line.vec.2

theorem charVal_zero_zero {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) :
    charVal F 0 0 = (aug F : CycInt p) := by
  unfold charVal
  rw [aug_eq_sum_abelianSum]
  simp

/-- The Galois isomorphism `Gal(CycField p / ℚ) ≃* (ZMod p)ˣ`. -/
noncomputable def cycGalEquiv (p : ℕ) [Fact p.Prime] :
    (CycField p ≃ₐ[ℚ] CycField p) ≃* (ZMod p)ˣ :=
  IsCyclotomicExtension.autEquivPow (CycField p)
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)

theorem cycGalEquiv_symm_apply_omegaField (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    (cycGalEquiv p).symm u (omegaField p) = omegaField p ^ (u : ZMod p).val := by
  have hspec := (omegaField_isPrimitiveRoot p).autToPow_spec ℚ ((cycGalEquiv p).symm u)
  have hpow : (omegaField_isPrimitiveRoot p).autToPow ℚ ((cycGalEquiv p).symm u) = u := by
    change (cycGalEquiv p) ((cycGalEquiv p).symm u) = u
    exact (cycGalEquiv p).apply_symm_apply u
  rw [hpow] at hspec
  simpa [omegaField] using hspec.symm

theorem cycGalEquiv_symm_apply_charLineVal {p : ℕ} [Fact p.Prime]
    (F : MetacyclicGroup p → ℤ) (line : LineP p) (u : (ZMod p)ˣ) :
    (cycGalEquiv p).symm u (charLineVal F line : CycField p) =
      (charVal F ((u : ZMod p) * line.vec.1) ((u : ZMod p) * line.vec.2) : CycField p) := by
  unfold charLineVal charVal
  push_cast
  simp only [map_sum, map_mul, map_intCast, map_pow, omega_coe,
    cycGalEquiv_symm_apply_omegaField]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← pow_zmod_mul (omegaField_isPrimitiveRoot p).pow_eq_one]
  congr 2
  ring

theorem norm_charLineVal_coe {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ)
    (line : LineP p) :
    ((Algebra.norm ℤ (charLineVal F line) : ℤ) : CycField p) =
      ∏ u : (ZMod p)ˣ,
        (charVal F ((u : ZMod p) * line.vec.1) ((u : ZMod p) * line.vec.2) : CycField p) := by
  have hnormInt :
      ((Algebra.norm ℤ (charLineVal F line) : ℤ) : ℚ) =
        Algebra.norm ℚ (charLineVal F line : CycField p) :=
    Algebra.coe_norm_int (charLineVal F line)
  have hcast :
      ((Algebra.norm ℤ (charLineVal F line) : ℤ) : CycField p) =
        algebraMap ℚ (CycField p) (Algebra.norm ℚ (charLineVal F line : CycField p)) := by
    rw [← hnormInt, map_intCast]
  rw [hcast, Algebra.norm_eq_prod_automorphisms]
  rw [← (cycGalEquiv p).symm.prod_comp]
  refine Finset.prod_congr rfl fun u _ => ?_
  exact cycGalEquiv_symm_apply_charLineVal F line u

theorem trace_charLineVal_pow_coe {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ)
    (line : LineP p) (n : ℕ) :
    ((Algebra.trace ℤ (CycInt p) (charLineVal F line ^ n) : ℤ) : CycField p) =
      ∑ u : (ZMod p)ˣ,
        (charVal F ((u : ZMod p) * line.vec.1) ((u : ZMod p) * line.vec.2) : CycField p) ^ n := by
  have htrInt :
      ((Algebra.trace ℤ (CycInt p) (charLineVal F line ^ n) : ℤ) : ℚ) =
        Algebra.trace ℚ (CycField p) ((charLineVal F line ^ n : CycInt p) : CycField p) :=
    Algebra.coe_trace_int (charLineVal F line ^ n)
  have hcast :
      ((Algebra.trace ℤ (CycInt p) (charLineVal F line ^ n) : ℤ) : CycField p) =
        algebraMap ℚ (CycField p)
          (Algebra.trace ℚ (CycField p) ((charLineVal F line ^ n : CycInt p) : CycField p)) := by
    rw [← htrInt, map_intCast]
  rw [hcast, trace_eq_sum_automorphisms]
  rw [← (cycGalEquiv p).symm.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  change ((cycGalEquiv p).symm u) ((charLineVal F line : CycField p) ^ n) = _
  rw [map_pow, cycGalEquiv_symm_apply_charLineVal]

/-- Character orthogonality for the `p`-th power of the abelianized group ring element:
`p^2 * thetaVal F = (aug F)^p + ∑_{L ∈ P^1(F_p)} Tr((charLineVal F L)^p)`. -/
theorem p_sq_mul_thetaVal_eq {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ) :
    (p : ℤ) ^ 2 * thetaVal F =
      aug F ^ p + ∑ line : LineP p, Algebra.trace ℤ (CycInt p) (charLineVal F line ^ p) := by
  apply Int.cast_injective (α := CycField p)
  push_cast
  have hrhs :
      (aug F : CycField p) ^ p +
          ∑ line : LineP p,
            ((Algebra.trace ℤ (CycInt p) (charLineVal F line ^ p) : ℤ) : CycField p) =
        ∑ pair : ZMod p × ZMod p, (charVal F pair.1 pair.2 : CycField p) ^ p := by
    simp_rw [trace_charLineVal_pow_coe]
    rw [← Fintype.sum_prod_type']
    have hnzSum :
        ∑ item : LineP p × (ZMod p)ˣ,
            (charVal F ((item.2 : ZMod p) * item.1.vec.1) ((item.2 : ZMod p) * item.1.vec.2) :
              CycField p) ^ p =
          ∑ nz : { pair : ZMod p × ZMod p // pair ≠ (0, 0) },
            (charVal F nz.1.1 nz.1.2 : CycField p) ^ p :=
      (LineP.prodUnitsEquivNonzero p).sum_comp
        (fun nz => (charVal F nz.1.1 nz.1.2 : CycField p) ^ p)
    rw [hnzSum]
    have hsplit :
        ∑ pair : ZMod p × ZMod p, (charVal F pair.1 pair.2 : CycField p) ^ p =
          (charVal F 0 0 : CycField p) ^ p +
            ∑ nz : { pair : ZMod p × ZMod p // pair ≠ (0, 0) },
              (charVal F nz.1.1 nz.1.2 : CycField p) ^ p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : ZMod p), (0 : ZMod p)))]
      congr 1
      rw [Finset.sum_subtype (Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)))]
      intro pair
      simp
    rw [hsplit, charVal_zero_zero]
    simp
  rw [hrhs]
  have hcharPow : ∀ (u v : ZMod p),
      (charVal F u v : CycField p) ^ p =
        ∑ seq : ZMod p → ZMod p × ZMod p,
          (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
            omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val *
            omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val := by
    intro u v
    have hsumProd :
        (charVal F u v : CycField p) =
          ∑ pair : ZMod p × ZMod p,
            (abelianSum F pair.1 pair.2 : CycField p) * omegaField p ^ (u * pair.1 + v * pair.2).val := by
      unfold charVal
      push_cast
      rw [Fintype.sum_prod_type]
      simp [omega_coe]
    rw [hsumProd]
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    calc
      (∑ pair : ZMod p × ZMod p,
          (abelianSum F pair.1 pair.2 : CycField p) *
            omegaField p ^ (u * pair.1 + v * pair.2).val) ^ p
          = ∏ _idx : ZMod p, ∑ pair : ZMod p × ZMod p,
              (abelianSum F pair.1 pair.2 : CycField p) *
                omegaField p ^ (u * pair.1 + v * pair.2).val := by
              rw [Finset.prod_const, Finset.card_univ, hcard]
      _ = ∑ seq : ZMod p → ZMod p × ZMod p,
            ∏ idx : ZMod p,
              ((abelianSum F (seq idx).1 (seq idx).2 : CycField p) *
                omegaField p ^ (u * (seq idx).1 + v * (seq idx).2).val) := by
              rw [Fintype.prod_sum]
      _ = ∑ seq : ZMod p → ZMod p × ZMod p,
            (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
              omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val *
              omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val := by
              refine Finset.sum_congr rfl fun seq _ => ?_
              rw [Finset.prod_mul_distrib, mul_assoc]
              congr 1
              have hprodPow :
                  ∏ idx : ZMod p, omegaField p ^ (u * (seq idx).1 + v * (seq idx).2).val =
                    omegaField p ^ (∑ idx : ZMod p, (u * (seq idx).1 + v * (seq idx).2)).val := by
                have hfin : ∀ s : Finset (ZMod p),
                    ∏ idx ∈ s, omegaField p ^ (u * (seq idx).1 + v * (seq idx).2).val =
                      omegaField p ^ (∑ idx ∈ s, (u * (seq idx).1 + v * (seq idx).2)).val := by
                  intro s
                  induction s using Finset.cons_induction with
                  | empty => simp
                  | cons a s ha ih =>
                      rw [Finset.prod_cons, Finset.sum_cons, ih,
                        ← pow_zmod_add (omegaField_isPrimitiveRoot p).pow_eq_one]
                exact hfin Finset.univ
              rw [hprodPow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                pow_zmod_add (omegaField_isPrimitiveRoot p).pow_eq_one]
  rw [Fintype.sum_prod_type]
  simp_rw [hcharPow]
  trans ∑ seq : ZMod p → ZMod p × ZMod p,
      (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
        (∑ u : ZMod p, omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val) *
        (∑ v : ZMod p, omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val)
  · unfold thetaVal
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun seq _ => ?_
    rw [sum_pow_zmod_mul_eq (omegaField_isPrimitiveRoot p),
      sum_pow_zmod_mul_eq (omegaField_isPrimitiveRoot p)]
    by_cases hsumFst : ∑ idx : ZMod p, (seq idx).1 = 0
    · by_cases hsumSnd : ∑ idx : ZMod p, (seq idx).2 = 0
      · simp [hsumFst, hsumSnd]
        ring
      · simp [hsumFst, hsumSnd]
    · simp [hsumFst]
  · symm
    calc
      ∑ u : ZMod p, ∑ v : ZMod p, ∑ seq : ZMod p → ZMod p × ZMod p,
          (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
            omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val *
            omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val
          = ∑ u : ZMod p, ∑ seq : ZMod p → ZMod p × ZMod p, ∑ v : ZMod p,
              (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
                omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val *
                omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ seq : ZMod p → ZMod p × ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
            (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
              omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val *
              omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val := Finset.sum_comm
      _ = ∑ seq : ZMod p → ZMod p × ZMod p,
            (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
              (∑ u : ZMod p, omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val) *
              (∑ v : ZMod p, omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val) := by
            refine Finset.sum_congr rfl fun seq _ => ?_
            calc
              ∑ u : ZMod p, ∑ v : ZMod p,
                  (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
                    omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val *
                    omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val
                  = ∑ u : ZMod p,
                      ((∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
                        omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val) *
                        (∑ v : ZMod p, omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val) := by
                    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
              _ = (∑ u : ZMod p,
                    (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
                      omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val) *
                    (∑ v : ZMod p, omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val) :=
                  (Finset.sum_mul _ _ _).symm
              _ = (∏ idx : ZMod p, (abelianSum F (seq idx).1 (seq idx).2 : CycField p)) *
                    (∑ u : ZMod p, omegaField p ^ (u * ∑ idx : ZMod p, (seq idx).1).val) *
                    (∑ v : ZMod p, omegaField p ^ (v * ∑ idx : ZMod p, (seq idx).2).val) := by
                  rw [← Finset.mul_sum]

/-! ### Explicit degree-`p` representation over `CycInt p` -/

/-- Companion matrix of `X^p - ω` over `CycInt p`. -/
noncomputable def matT (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) (CycInt p) :=
  fun row col =>
    if row.val = col.val + 1 then 1
    else if row.val = 0 ∧ col.val + 1 = p then omega p
    else 0

/-- Diagonal matrix `diag(1, ω, ..., ω^(p-1))` over `CycInt p`. -/
noncomputable def matU (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) (CycInt p) :=
  Matrix.diagonal (fun idx : Fin p => omega p ^ idx.val)

theorem matU_pow (p : ℕ) [NeZero p] (k : ℕ) :
    matU p ^ k = Matrix.diagonal (fun idx : Fin p => (omega p ^ idx.val) ^ k) := by
  unfold matU
  rw [Matrix.diagonal_pow]
  rfl

theorem matU_pow_prime (p : ℕ) [NeZero p] : matU p ^ p = 1 := by
  rw [matU_pow]
  refine Matrix.ext fun row col => ?_
  by_cases hrc : row = col
  · subst hrc
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← pow_mul, mul_comm row.val p, pow_mul, omega_pow_prime, one_pow]
  · simp [Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc]

theorem matU_mul_matT (p : ℕ) [Fact p.Prime] :
    matU p * matT p = omega p • (matT p * matU p) := by
  refine Matrix.ext fun row col => ?_
  simp only [matU, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  unfold matT
  split_ifs with hstep hwrap
  · rw [hstep, pow_succ, mul_one, one_mul, mul_comm]
  · rcases hwrap with ⟨hrow, hcol⟩
    rw [hrow, pow_zero, one_mul]
    have hpow : omega p ^ col.val * omega p = 1 := by
      rw [← pow_succ, hcol, omega_pow_prime]
    calc
      omega p = omega p * 1 := (mul_one _).symm
      _ = omega p * (omega p ^ col.val * omega p) := by rw [hpow]
      _ = omega p * (omega p * omega p ^ col.val) := by ring
  · simp

/-- Explicit formula for `matT p ^ k` when `k ≤ p`. -/
theorem matT_pow_apply {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k ≤ p) (row col : Fin p) :
    (matT p ^ k) row col =
      if row.val = col.val + k then 1
      else if row.val + p = col.val + k then omega p
      else 0 := by
  induction k generalizing row col with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, add_zero]
      by_cases hrc : row = col
      · subst hrc
        simp
      · have hne : row.val ≠ col.val := fun h => hrc (Fin.ext h)
        have hlt : row.val + p ≠ col.val := by omega
        simp [hrc, hne, hlt]
  | succ m ih =>
      have hm : m ≤ p := Nat.le_of_succ_le hk
      rw [pow_succ, Matrix.mul_apply]
      have hmid :
          ∑ mid : Fin p, (matT p ^ m) row mid * matT p mid col =
            if hcol : col.val + 1 < p then
              (matT p ^ m) row ⟨col.val + 1, hcol⟩
            else
              (matT p ^ m) row ⟨0, (Fact.out : p.Prime).pos⟩ * omega p := by
        by_cases hcol : col.val + 1 < p
        · rw [dite_eq_left hcol]
          rw [Finset.sum_eq_single ⟨col.val + 1, hcol⟩]
          · simp [matT]
          · intro mid _ hne
            have hmne : mid.val ≠ col.val + 1 := fun h => hne (Fin.ext h)
            have hcolNe : col.val + 1 ≠ p := ne_of_lt hcol
            simp [matT, hmne, hcolNe]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right hcol]
          have hcolEq : col.val + 1 = p := by omega
          have hpNe : (0 : ℕ) ≠ p := (Fact.out : p.Prime).ne_zero.symm
          rw [Finset.sum_eq_single ⟨0, (Fact.out : p.Prime).pos⟩]
          · simp [matT, hcolEq, hpNe]
          · intro mid _ hne
            have hmne : mid.val ≠ 0 := fun h => hne (Fin.ext h)
            have hmidNe : mid.val ≠ col.val + 1 := by omega
            simp [matT, hmne, hmidNe]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
      rw [hmid]
      by_cases hcol : col.val + 1 < p
      · rw [dite_eq_left hcol, ih hm]
        simp only [add_assoc, add_comm 1 m]
      · rw [dite_eq_right hcol, ih hm]
        have hcolEq : col.val + 1 = p := by omega
        by_cases hrowM : row.val = m
        · have hrowNe : row.val ≠ col.val + (m + 1) := by omega
          have hrowWrap : row.val + p = col.val + (m + 1) := by omega
          rw [ite_eq_right hrowNe, ite_eq_left hrowWrap]
          simp [hrowM]
        · have hrowNe : row.val ≠ col.val + (m + 1) := by omega
          have hrowWrap : row.val + p ≠ col.val + (m + 1) := by omega
          have hzeroNe : row.val + p ≠ m := by omega
          rw [ite_eq_right hrowNe, ite_eq_right hrowWrap]
          simp [hrowM, hzeroNe]

theorem matT_pow_prime (p : ℕ) [Fact p.Prime] :
    matT p ^ p = omega p • (1 : Matrix (Fin p) (Fin p) (CycInt p)) := by
  refine Matrix.ext fun row col => ?_
  rw [matT_pow_apply p (le_refl p) row col]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hlt : row.val ≠ col.val + p := by omega
  rw [ite_eq_right hlt]
  by_cases hrc : row = col
  · subst hrc
    simp
  · have hne : row.val + p ≠ col.val + p := fun h => hrc (Fin.ext (Nat.add_right_cancel h))
    rw [ite_eq_right hne, ite_eq_right hrc]

/-- The degree-`p` representation of `F ∈ ℤ[G_p]` over `CycInt p`. -/
noncomputable def degPRep {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) :
    Matrix (Fin p) (Fin p) (CycInt p) :=
  ∑ g : MetacyclicGroup p, (F g : CycInt p) • (matT p ^ g.fst.val * matU p ^ g.snd.val)

/-- Determinant `Δ(F) = det (degPRep F) ∈ CycInt p` of the degree-`p` representation. -/
noncomputable def deltaVal {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) : CycInt p :=
  Matrix.det (degPRep F)

/-! ### Explicit `p^3 × p^3` partial Fourier block-diagonalization over `CycSqField p` -/

/-- Algebra embedding `CycField p →ₐ[ℚ] CycSqField p` sending `omegaField p ↦ zetaSq p ^ p`. -/
noncomputable def embedCyc (p : ℕ) [Fact p.Prime] : CycField p →ₐ[ℚ] CycSqField p :=
  ((omegaField_isPrimitiveRoot p).embeddingsEquivPrimitiveRoots (CycSqField p)
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm
    ⟨zetaSq p ^ p,
      (mem_primitiveRoots (Fact.out : p.Prime).pos).2 (zetaSq_pow_prime_isPrimitiveRoot p)⟩

theorem embedCyc_omegaField (p : ℕ) [Fact p.Prime] :
    embedCyc p (omegaField p) = zetaSq p ^ p := by
  let equiv :=
    (omegaField_isPrimitiveRoot p).embeddingsEquivPrimitiveRoots (CycSqField p)
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)
  let root : primitiveRoots p (CycSqField p) :=
    ⟨zetaSq p ^ p,
      (mem_primitiveRoots (Fact.out : p.Prime).pos).2 (zetaSq_pow_prime_isPrimitiveRoot p)⟩
  have hcoe :=
    IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe
      (omegaField_isPrimitiveRoot p) (CycSqField p)
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) (equiv.symm root)
  rw [Equiv.apply_symm_apply] at hcoe
  exact hcoe.symm

/-- Galois equivalence `Gal(CycSqField p / ℚ) ≃* (ZMod (p^2))ˣ`. -/
noncomputable def cycSqGalEquiv (p : ℕ) [Fact p.Prime] :
    (CycSqField p ≃ₐ[ℚ] CycSqField p) ≃* (ZMod (p ^ 2))ˣ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  exact IsCyclotomicExtension.autEquivPow (CycSqField p)
    (Polynomial.cyclotomic.irreducible_rat (pow_pos (Fact.out : p.Prime).pos 2))

theorem cycSqGalEquiv_symm_apply_zetaSq (p : ℕ) [Fact p.Prime] (u : (ZMod (p ^ 2))ˣ) :
    (cycSqGalEquiv p).symm u (zetaSq p) = zetaSq p ^ (u : ZMod (p ^ 2)).val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hspec := (zetaSq_isPrimitiveRoot p).autToPow_spec ℚ ((cycSqGalEquiv p).symm u)
  have hpow : (zetaSq_isPrimitiveRoot p).autToPow ℚ ((cycSqGalEquiv p).symm u) = u := by
    change (cycSqGalEquiv p) ((cycSqGalEquiv p).symm u) = u
    exact (cycSqGalEquiv p).apply_symm_apply u
  rw [hpow] at hspec
  simpa [zetaSq] using hspec.symm

/-- Reduction homomorphism `(ZMod (p^2))ˣ →* (ZMod p)ˣ`. -/
def unitsModP (p : ℕ) [Fact p.Prime] : (ZMod (p ^ 2))ˣ →* (ZMod p)ˣ :=
  Units.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toMonoidHom

theorem unitsModP_val (p : ℕ) [Fact p.Prime] (u : (ZMod (p ^ 2))ˣ) :
    ((unitsModP p u : (ZMod p)ˣ) : ZMod p) =
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (u : ZMod (p ^ 2)) := rfl

/-- Restriction of `τ_u ∈ Gal(CycSqField p / ℚ)` to `embedCyc (CycField p)` agrees with
`σ_{unitsModP u} ∈ Gal(CycField p / ℚ)`. -/
theorem cycSqGalEquiv_symm_comp_embedCyc (p : ℕ) [Fact p.Prime] (u : (ZMod (p ^ 2))ˣ) (x : CycField p) :
    (cycSqGalEquiv p).symm u (embedCyc p x) =
      embedCyc p ((cycGalEquiv p).symm (unitsModP p u) x) := by
  have hhom :
      ((cycSqGalEquiv p).symm u).toAlgHom.comp (embedCyc p) =
        (embedCyc p).comp ((cycGalEquiv p).symm (unitsModP p u)).toAlgHom := by
    apply ((omegaField_isPrimitiveRoot p).powerBasis ℚ).algHom_ext
    simp only [AlgHom.comp_apply, IsPrimitiveRoot.powerBasis_gen]
    change (cycSqGalEquiv p).symm u (embedCyc p (omegaField p)) =
      embedCyc p ((cycGalEquiv p).symm (unitsModP p u) (omegaField p))
    rw [embedCyc_omegaField, map_pow, cycSqGalEquiv_symm_apply_zetaSq,
      cycGalEquiv_symm_apply_omegaField, map_pow, embedCyc_omegaField,
      ← pow_mul, mul_comm (u : ZMod (p ^ 2)).val p, pow_mul]
    have hcast :
        ((unitsModP p u : (ZMod p)ˣ) : ZMod p) = ((u : ZMod (p ^ 2)).val : ZMod p) := by
      rw [unitsModP_val]
      have hval : ((u : ZMod (p ^ 2)).val : ZMod (p ^ 2)) = (u : ZMod (p ^ 2)) :=
        ZMod.natCast_zmod_val _
      conv_lhs => rw [← hval]
      simp
    rw [hcast, pow_zmod_natCast (zetaSq_pow_prime_isPrimitiveRoot p).pow_eq_one]
  exact DFunLike.congr_fun hhom x

/-- Every fiber of `unitsModP p : (ZMod (p^2))ˣ →* (ZMod p)ˣ` has cardinality `p`. -/
theorem prod_over_unitsSq_via_unitsModP {p : ℕ} [Fact p.Prime] {M : Type*} [CommMonoid M]
    (f : (ZMod p)ˣ → M) :
    ∏ u : (ZMod (p ^ 2))ˣ, f (unitsModP p u) = (∏ a : (ZMod p)ˣ, f a) ^ p := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hcopAux : ∀ (a : (ZMod p)ˣ) (t : ZMod p),
      Nat.Coprime ((a : ZMod p).val + p * t.val) (p ^ 2) := fun a t => by
    have hcop : Nat.Coprime (a : ZMod p).val p := ZMod.val_coe_unit_coprime a
    have hadd : Nat.Coprime ((a : ZMod p).val + p * t.val) p := by
      simpa [Nat.coprime_add_mul_right_left, mul_comm] using hcop
    exact hadd.pow_right 2
  let liftUnit : (ZMod p)ˣ × ZMod p → (ZMod (p ^ 2))ˣ :=
    fun pair => ZMod.unitOfCoprime ((pair.1 : ZMod p).val + p * pair.2.val) (hcopAux pair.1 pair.2)
  let hbij : (ZMod p)ˣ × ZMod p ≃ (ZMod (p ^ 2))ˣ :=
    { toFun := liftUnit
      invFun := fun u => (unitsModP p u, ((u : ZMod (p ^ 2)).val / p : ℕ))
      left_inv := fun pair => by
        rcases pair with ⟨a, t⟩
        have hpPos : 0 < p := (Fact.out : p.Prime).pos
        have haLt : (a : ZMod p).val < p := (a : ZMod p).val_lt
        have htLt : t.val < p := t.val_lt
        have hbound : (a : ZMod p).val + p * t.val < p ^ 2 := by
          calc
            (a : ZMod p).val + p * t.val < p + p * t.val := Nat.add_lt_add_right haLt _
            _ = p * (t.val + 1) := by ring
            _ ≤ p * p := Nat.mul_le_mul_left p htLt
            _ = p ^ 2 := (pow_two p).symm
        have hval : ((liftUnit (a, t) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val =
            (a : ZMod p).val + p * t.val := by
          dsimp only [liftUnit]
          simp only [ZMod.coe_unitOfCoprime]
          exact ZMod.val_natCast_of_lt hbound
        refine Prod.ext (Units.ext ?_) ?_
        · dsimp only
          rw [unitsModP_val]
          dsimp only [liftUnit]
          rw [ZMod.coe_unitOfCoprime, map_natCast]
          push_cast
          simp
        · dsimp only
          rw [hval, Nat.add_mul_div_left _ _ hpPos, Nat.div_eq_of_lt haLt, zero_add,
            ZMod.natCast_zmod_val]
      right_inv := fun u => by
        have hpPos : 0 < p := (Fact.out : p.Prime).pos
        have hdivLt : (u : ZMod (p ^ 2)).val / p < p := by
          have huLt : (u : ZMod (p ^ 2)).val < p * p := by simpa [pow_two] using u.val.val_lt
          exact Nat.div_lt_of_lt_mul huLt
        have hmod :
            ((unitsModP p u : (ZMod p)ˣ) : ZMod p).val = (u : ZMod (p ^ 2)).val % p := by
          rw [unitsModP_val]
          have hval : ((u : ZMod (p ^ 2)).val : ZMod (p ^ 2)) = (u : ZMod (p ^ 2)) :=
            ZMod.natCast_zmod_val _
          conv_lhs => rw [← hval]
          rw [map_natCast, ZMod.val_natCast]
        have hdiv : (((u : ZMod (p ^ 2)).val / p : ℕ) : ZMod p).val = (u : ZMod (p ^ 2)).val / p :=
          ZMod.val_natCast_of_lt hdivLt
        apply Units.ext
        dsimp only [liftUnit]
        simp only [ZMod.coe_unitOfCoprime]
        rw [hmod, hdiv, Nat.mod_add_div, ZMod.natCast_zmod_val] }
  rw [← hbij.prod_comp, Fintype.prod_prod_type]
  have hproj : ∀ (a : (ZMod p)ˣ) (t : ZMod p), unitsModP p (hbij (a, t)) = a := by
    intro a t
    exact congrArg Prod.fst (hbij.left_inv (a, t))
  simp_rw [hproj, Finset.prod_const, Finset.card_univ, ZMod.card, Finset.prod_pow]

/-- The twisting factor `twist p b` is a unit of `ZMod (p^2)`. -/
def twistUnit (p : ℕ) [NeZero p] (b : ZMod p) : (ZMod (p ^ 2))ˣ where
  val := MetacyclicGroup.twist p b
  inv := MetacyclicGroup.twist p (-b)
  val_inv := MetacyclicGroup.twist_mul_neg p b
  inv_val := MetacyclicGroup.twist_neg_mul p b

/-- Splitting of `ZMod (p^2) × ZMod p` into abelian (`p ∣ u`) and nonabelian (`p ∤ u`) blocks,
with index order `(inner, block)` matching `Matrix.blockDiagonal`. -/
def splitIndexEquiv (p : ℕ) [Fact p.Prime] :
    (ZMod p × ZMod p) ⊕ (ZMod p × (ZMod (p ^ 2))ˣ) ≃ ZMod (p ^ 2) × ZMod p where
  toFun
    | Sum.inl pair => ((p : ZMod (p ^ 2)) * (pair.2.val : ZMod (p ^ 2)), pair.1)
    | Sum.inr pair => ((pair.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pair.1), pair.1)
  invFun pair :=
    if hdvd : p ∣ pair.1.val then
      Sum.inl (pair.2, ((pair.1.val / p : ℕ) : ZMod p))
    else
      Sum.inr (pair.2, ZMod.unitOfCoprime pair.1.val
        ((((Fact.out : p.Prime).coprime_iff_not_dvd.2 hdvd).symm).pow_right 2) *
          twistUnit p pair.2)
  left_inv item := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
    have hpPos : 0 < p := (Fact.out : p.Prime).pos
    cases item with
    | inl pair =>
        rcases pair with ⟨r, m⟩
        have hmLt : m.val < p := m.val_lt
        have hbound : p * m.val < p ^ 2 := by
          calc
            p * m.val < p * p := Nat.mul_lt_mul_of_pos_left hmLt hpPos
            _ = p ^ 2 := (pow_two p).symm
        have hval : ((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2))).val = p * m.val := by
          have hcast : (p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) =
              ((p * m.val : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
          rw [hcast, ZMod.val_natCast_of_lt hbound]
        have hdvd : p ∣ ((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2))).val := by
          rw [hval]; exact dvd_mul_right p m.val
        simp only [dite_eq_left hdvd, Sum.inl.injEq, Prod.mk.injEq, true_and]
        rw [hval, Nat.mul_div_cancel_left _ hpPos, ZMod.natCast_zmod_val]
    | inr pair =>
        rcases pair with ⟨r, w⟩
        have hunit : IsUnit ((w : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-r)) :=
          (w.isUnit).mul (twistUnit p (-r)).isUnit
        have hndvd : ¬ p ∣ ((w : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-r)).val := by
          intro hdvd
          have hcop : Nat.Coprime ((w : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-r)).val (p ^ 2) :=
            ZMod.val_coe_unit_coprime hunit.unit
          have hcopP : Nat.Coprime ((w : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-r)).val p :=
            hcop.coprime_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0))
          exact absurd ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hcopP.symm)
            (not_not.2 hdvd)
        simp only [dite_eq_right hndvd, Sum.inr.injEq, Prod.mk.injEq, true_and]
        apply Units.ext
        simp only [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val, twistUnit]
        rw [mul_assoc, MetacyclicGroup.twist_neg_mul, mul_one]
  right_inv pair := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
    rcases pair with ⟨u, r⟩
    by_cases hdvd : p ∣ u.val
    · simp only [dite_eq_left hdvd, Prod.mk.injEq, and_true]
      have hdivLt : u.val / p < p := by
        have huLt : u.val < p * p := by simpa [pow_two] using u.val_lt
        exact Nat.div_lt_of_lt_mul huLt
      rw [ZMod.val_natCast_of_lt hdivLt]
      have hcast : ((p * (u.val / p) : ℕ) : ZMod (p ^ 2)) = u := by
        rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
      simpa [Nat.cast_mul] using hcast
    · simp only [dite_eq_right hdvd, Prod.mk.injEq, and_true, Units.val_mul, ZMod.coe_unitOfCoprime,
        ZMod.natCast_zmod_val, twistUnit]
      rw [mul_assoc, MetacyclicGroup.twist_mul_neg, mul_one]

/-- Helper: `p * m * twist p k = p * m` in `ZMod (p^2)`. -/
theorem p_mul_twist_eq (p : ℕ) (m : ZMod (p ^ 2)) (k : ZMod p) :
    (p : ZMod (p ^ 2)) * m * MetacyclicGroup.twist p k = (p : ZMod (p ^ 2)) * m := by
  rw [MetacyclicGroup.twist_eq]
  have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    simpa [pow_two, Nat.cast_mul] using hcast
  calc
    (p : ZMod (p ^ 2)) * m * (1 + (k.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
        = (p : ZMod (p ^ 2)) * m +
          m * (k.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
    _ = (p : ZMod (p ^ 2)) * m := by rw [hpSq, mul_zero, add_zero]

/-- The `(r, s)` entry of the `p × p` nonabelian block `nonabBlock F w` over `CycSqField p`. -/
noncomputable def nonabBlock {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ)
    (w : (ZMod (p ^ 2))ˣ) : Matrix (ZMod p) (ZMod p) (CycSqField p) :=
  fun row col =>
    ∑ d : ZMod (p ^ 2),
      (F ⟨d, row - col⟩ : CycSqField p) *
        zetaSq p ^ (-((w : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-row) * d)).val

/-- The `(r, s)` entry of the `p × p` abelian block `abBlock F m` over `CycSqField p`. -/
noncomputable def abBlock {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ)
    (m : ZMod p) : Matrix (ZMod p) (ZMod p) (CycSqField p) :=
  fun row col =>
    ∑ d : ZMod (p ^ 2),
      (F ⟨d, row - col⟩ : CycSqField p) *
        zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val

/-- Determinant of the circulant block `abBlock F m` equals `∏ n, charVal F (-m) (-n)`. -/
theorem det_abBlock {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ) (m : ZMod p) :
    Matrix.det (abBlock F m) =
      ∏ n : ZMod p, embedCyc p (charVal F (-m) (-n) : CycField p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  set wK : CycSqField p := zetaSq p ^ p with hwK
  have hwKPrim : IsPrimitiveRoot wK p := zetaSq_pow_prime_isPrimitiveRoot p
  have hpNe : (p : CycSqField p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let dft : Matrix (ZMod p) (ZMod p) (CycSqField p) :=
    fun row col => wK ^ (-(row * col)).val
  let dftInv : Matrix (ZMod p) (ZMod p) (CycSqField p) :=
    fun row col => (p : CycSqField p)⁻¹ * wK ^ (col * row).val
  have hdftMul : dft * dftInv = 1 := by
    refine Matrix.ext fun row col => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [dft, dftInv]
    have hsum :
        ∑ mid : ZMod p, wK ^ (-(row * mid)).val * ((p : CycSqField p)⁻¹ * wK ^ (col * mid).val) =
          (p : CycSqField p)⁻¹ * ∑ mid : ZMod p, wK ^ (mid * (col - row)).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mid _ => ?_
      rw [← mul_assoc, mul_comm (wK ^ (-(row * mid)).val), mul_assoc,
        ← pow_zmod_add hwKPrim.pow_eq_one]
      congr 2
      have hring : -(row * mid) + col * mid = mid * (col - row) := by ring
      rw [hring]
    rw [hsum, sum_pow_zmod_mul_eq hwKPrim]
    by_cases hrc : row = col
    · subst hrc
      simp [hpNe]
    · have hne : col - row ≠ 0 := sub_ne_zero.2 (Ne.symm hrc)
      simp [hrc, hne]
  have hdetMul : Matrix.det (dft * abBlock F m * dftInv) = Matrix.det (abBlock F m) := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det dft), mul_assoc, ← Matrix.det_mul,
      hdftMul, Matrix.det_one, mul_one]
  have hdiag :
      dft * abBlock F m * dftInv =
        Matrix.diagonal (fun n : ZMod p => embedCyc p (charVal F (-m) (-n) : CycField p)) := by
    refine Matrix.ext fun row col => ?_
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hmulL : ∀ s : ZMod p,
        (dft * abBlock F m) row s =
          ∑ r : ZMod p, wK ^ (-(row * r)).val *
            (∑ d : ZMod (p ^ 2), (F ⟨d, r - s⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val) := by
      intro s
      rw [Matrix.mul_apply]
      rfl
    simp_rw [hmulL]
    dsimp only [dftInv]
    have hexpand :
        ∑ s : ZMod p,
          (∑ r : ZMod p, wK ^ (-(row * r)).val *
            (∑ d : ZMod (p ^ 2), (F ⟨d, r - s⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val)) *
          ((p : CycSqField p)⁻¹ * wK ^ (col * s).val) =
        (p : CycSqField p)⁻¹ *
          ∑ d : ZMod (p ^ 2), ∑ j : ZMod p,
            (F ⟨d, j⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
              wK ^ (-(row * j)).val *
              (∑ s : ZMod p, wK ^ (s * (col - row)).val) := by
      have hreindex : ∀ s : ZMod p,
          (∑ r : ZMod p, wK ^ (-(row * r)).val *
            (∑ d : ZMod (p ^ 2), (F ⟨d, r - s⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val)) =
          ∑ j : ZMod p, wK ^ (-(row * (j + s))).val *
            (∑ d : ZMod (p ^ 2), (F ⟨d, j⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val) := by
        intro s
        rw [← Equiv.sum_comp (Equiv.addRight s)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      simp_rw [hreindex]
      trans ∑ s : ZMod p, ∑ j : ZMod p, ∑ d : ZMod (p ^ 2),
          (p : CycSqField p)⁻¹ *
            ((F ⟨d, j⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
              wK ^ (-(row * j)).val * wK ^ (s * (col - row)).val)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hpowSplit :
            wK ^ (-(row * (j + s))).val * wK ^ (col * s).val =
              wK ^ (-(row * j)).val * wK ^ (s * (col - row)).val := by
          rw [← pow_zmod_add hwKPrim.pow_eq_one, ← pow_zmod_add hwKPrim.pow_eq_one]
          congr 2
          ring
        calc
          wK ^ (-(row * (j + s))).val *
              ((F ⟨d, j⟩ : CycSqField p) *
                zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val) *
              ((p : CycSqField p)⁻¹ * wK ^ (col * s).val)
              = (p : CycSqField p)⁻¹ *
                  ((F ⟨d, j⟩ : CycSqField p) *
                    zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
                    (wK ^ (-(row * (j + s))).val * wK ^ (col * s).val)) := by ring
          _ = (p : CycSqField p)⁻¹ *
                ((F ⟨d, j⟩ : CycSqField p) *
                  zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
                  wK ^ (-(row * j)).val * wK ^ (s * (col - row)).val) := by
              rw [hpowSplit]; ring
      · have hpullInv :
            ∑ s : ZMod p, ∑ j : ZMod p, ∑ d : ZMod (p ^ 2),
                (p : CycSqField p)⁻¹ *
                  ((F ⟨d, j⟩ : CycSqField p) *
                    zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
                    wK ^ (-(row * j)).val * wK ^ (s * (col - row)).val) =
              (p : CycSqField p)⁻¹ *
                ∑ s : ZMod p, ∑ j : ZMod p, ∑ d : ZMod (p ^ 2),
                  ((F ⟨d, j⟩ : CycSqField p) *
                    zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
                    wK ^ (-(row * j)).val * wK ^ (s * (col - row)).val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
        rw [hpullInv]
        congr 1
        rw [Finset.sum_comm]
        trans ∑ j : ZMod p, ∑ d : ZMod (p ^ 2), ∑ s : ZMod p,
            (F ⟨d, j⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
              wK ^ (-(row * j)).val * wK ^ (s * (col - row)).val
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
    rw [hexpand]
    simp_rw [sum_pow_zmod_mul_eq hwKPrim]
    by_cases hrc : row = col
    · subst hrc
      simp only [sub_self, ↓reduceIte]
      have hcancel :
          (p : CycSqField p)⁻¹ *
            ∑ d : ZMod (p ^ 2), ∑ j : ZMod p,
              (F ⟨d, j⟩ : CycSqField p) *
                zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
                wK ^ (-(row * j)).val * (p : CycSqField p) =
          ∑ d : ZMod (p ^ 2), ∑ j : ZMod p,
            (F ⟨d, j⟩ : CycSqField p) *
              zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
              wK ^ (-(row * j)).val := by
        have hpull :
            ∑ d : ZMod (p ^ 2), ∑ j : ZMod p,
              (F ⟨d, j⟩ : CycSqField p) *
                zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
                wK ^ (-(row * j)).val * (p : CycSqField p) =
            (∑ d : ZMod (p ^ 2), ∑ j : ZMod p,
              (F ⟨d, j⟩ : CycSqField p) *
                zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) * d)).val *
                wK ^ (-(row * j)).val) * (p : CycSqField p) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]
        rw [hpull, ← mul_assoc, mul_comm ((p : CycSqField p)⁻¹), mul_assoc,
          inv_mul_cancel₀ hpNe, mul_one]
      rw [hcancel]
      rw [← (MetacyclicGroup.zmodSqEquiv p).sum_comp, Fintype.sum_prod_type]
      unfold charVal abelianSum
      push_cast
      simp only [map_sum, map_mul, map_intCast, map_pow, omega_coe, embedCyc_omegaField, ← hwK]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_assoc]
      congr 1
      have hzeta :
          zetaSq p ^ (-((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) *
              MetacyclicGroup.zmodSqEquiv p (i, t))).val =
            wK ^ (-(m * i)).val := by
        have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
          simpa [pow_two, Nat.cast_mul] using hcast
        have harg :
            -((p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) *
              MetacyclicGroup.zmodSqEquiv p (i, t)) =
            (p : ZMod (p ^ 2)) * (((-(m * i)).val : ℕ) : ZMod (p ^ 2)) := by
          have hprod :
              (p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) *
                MetacyclicGroup.zmodSqEquiv p (i, t) =
              (p : ZMod (p ^ 2)) * ((m.val * i.val : ℕ) : ZMod (p ^ 2)) := by
            change (p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) *
                ((i.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2))) = _
            push_cast
            calc
              (p : ZMod (p ^ 2)) * (m.val : ZMod (p ^ 2)) *
                  ((i.val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2)))
                  = (p : ZMod (p ^ 2)) * ((m.val : ZMod (p ^ 2)) * (i.val : ZMod (p ^ 2))) +
                    (m.val : ZMod (p ^ 2)) * (t.val : ZMod (p ^ 2)) *
                      ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
              _ = (p : ZMod (p ^ 2)) * ((m.val : ZMod (p ^ 2)) * (i.val : ZMod (p ^ 2))) := by
                    rw [hpSq, mul_zero, add_zero]
          rw [hprod]
          have hsumZMod : ((m.val * i.val + (-(m * i)).val : ℕ) : ZMod p) = 0 := by
            push_cast
            simp
          have hdvdP : p ∣ m.val * i.val + (-(m * i)).val :=
            (ZMod.natCast_eq_zero_iff _ p).1 hsumZMod
          rcases hdvdP with ⟨q, hq⟩
          have hzero :
              (p : ZMod (p ^ 2)) * ((m.val * i.val : ℕ) : ZMod (p ^ 2)) +
                (p : ZMod (p ^ 2)) * (((-(m * i)).val : ℕ) : ZMod (p ^ 2)) = 0 := by
            rw [← mul_add, ← Nat.cast_add, hq, Nat.cast_mul, ← mul_assoc, hpSq, zero_mul]
          exact neg_eq_of_add_eq_zero_right hzero
        rw [harg]
        have hlt : p * (-(m * i)).val < p ^ 2 := by
          calc
            p * (-(m * i)).val < p * p :=
              Nat.mul_lt_mul_of_pos_left (-(m * i)).val_lt (Fact.out : p.Prime).pos
            _ = p ^ 2 := (pow_two p).symm
        have hval :
            ((p : ZMod (p ^ 2)) * (((-(m * i)).val : ℕ) : ZMod (p ^ 2))).val =
              p * (-(m * i)).val := by
          have hcast :
              (p : ZMod (p ^ 2)) * (((-(m * i)).val : ℕ) : ZMod (p ^ 2)) =
                ((p * (-(m * i)).val : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
          rw [hcast, ZMod.val_natCast_of_lt hlt]
        rw [hval, pow_mul, ← hwK]
      rw [hzeta, ← pow_zmod_add hwKPrim.pow_eq_one]
      congr 2
      ring
    · have hne : col - row ≠ 0 := sub_ne_zero.2 (Ne.symm hrc)
      simp [hrc, hne]
  rw [← hdetMul, hdiag, Matrix.det_diagonal]

/-- Explicit Vandermonde diagonalization showing `det (nonabBlock F (-1)) = embedCyc (deltaVal F)`. -/
theorem det_nonabBlock_neg_one {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ) :
    Matrix.det (nonabBlock F (-1)) = embedCyc p (deltaVal F : CycField p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  set wK : CycSqField p := zetaSq p ^ p with hwK
  have hwKPrim : IsPrimitiveRoot wK p := zetaSq_pow_prime_isPrimitiveRoot p
  have hpNe : (p : CycSqField p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hzetaNe : zetaSq p ≠ 0 := (zetaSq_isPrimitiveRoot p).ne_zero (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  let alpha : ZMod p → CycSqField p := fun r => zetaSq p * wK ^ r.val
  have halphaEq : ∀ r : ZMod p, alpha r = zetaSq p ^ (MetacyclicGroup.twist p r).val := by
    intro r
    have hlt : 1 + r.val * p < p ^ 2 := by
      have hr : r.val < p := r.val_lt
      have honeLt : 1 < p := (Fact.out : p.Prime).one_lt
      calc
        1 + r.val * p < p + r.val * p := Nat.add_lt_add_right honeLt _
        _ = (r.val + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hr
        _ = p ^ 2 := (pow_two p).symm
    have htwVal : (MetacyclicGroup.twist p r).val = 1 + r.val * p := by
      rw [MetacyclicGroup.twist_eq]
      have hcast :
          (1 : ZMod (p ^ 2)) + (r.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
            ((1 + r.val * p : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt hlt]
    rw [htwVal, pow_add, pow_one, mul_comm r.val p, pow_mul, ← hwK]
  have halphaPowP : ∀ r : ZMod p, alpha r ^ p = wK := by
    intro r
    dsimp only [alpha]
    rw [mul_pow, ← pow_mul, mul_comm r.val p, pow_mul, hwKPrim.pow_eq_one, one_pow, mul_one]
  have halphaNe : ∀ r : ZMod p, alpha r ≠ 0 := by
    intro r
    exact mul_ne_zero hzetaNe (pow_ne_zero _ (hwKPrim.ne_zero (Fact.out : p.Prime).ne_zero))
  have halphaSubOne : ∀ r : ZMod p, alpha (r - 1) = wK⁻¹ * alpha r := by
    intro r
    dsimp only [alpha]
    have hmul : wK * wK ^ (r - 1).val = wK ^ r.val := by
      have hone : (1 : ZMod p).val = 1 := by
        have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
        exact ZMod.val_one p
      calc
        wK * wK ^ (r - 1).val = wK ^ (1 : ZMod p).val * wK ^ (r - 1).val := by rw [hone, pow_one]
        _ = wK ^ (1 + (r - 1)).val := (pow_zmod_add hwKPrim.pow_eq_one 1 (r - 1)).symm
        _ = wK ^ r.val := by simp
    have hwKNe : wK ≠ 0 := hwKPrim.ne_zero (Fact.out : p.Prime).ne_zero
    calc
      zetaSq p * wK ^ (r - 1).val = wK⁻¹ * (zetaSq p * (wK * wK ^ (r - 1).val)) := by
        field_simp [hwKNe]
      _ = wK⁻¹ * (zetaSq p * wK ^ r.val) := by rw [hmul]
  -- Embed `CycInt p` into `CycSqField p`
  let embInt : CycInt p →+* CycSqField p :=
    (embedCyc p).toRingHom.comp (algebraMap (CycInt p) (CycField p))
  have hembOmega : embInt (omega p) = wK := by
    change embedCyc p (omega p : CycField p) = wK
    rw [omega_coe, embedCyc_omegaField]
  let finToZMod : Fin p ≃ ZMod p := ZMod.finEquiv p
  let matV : Matrix (Fin p) (Fin p) (CycSqField p) :=
    fun row col => (alpha (finToZMod col))⁻¹ ^ row.val
  let matW : Matrix (Fin p) (Fin p) (CycSqField p) :=
    fun row col => (p : CycSqField p)⁻¹ * (alpha (finToZMod row)) ^ col.val
  have hVW : matV * matW = 1 := by
    refine Matrix.ext fun row col => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [matV, matW]
    have hsum :
        ∑ mid : Fin p,
            (alpha (finToZMod mid))⁻¹ ^ row.val *
              ((p : CycSqField p)⁻¹ * (alpha (finToZMod mid)) ^ col.val) =
          (p : CycSqField p)⁻¹ * ((zetaSq p)⁻¹ ^ row.val * zetaSq p ^ col.val) *
            ∑ r : ZMod p, wK ^ (r * ((col.val : ZMod p) - (row.val : ZMod p))).val := by
      rw [← finToZMod.sum_comp (fun r => wK ^ (r * ((col.val : ZMod p) - (row.val : ZMod p))).val)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mid _ => ?_
      set r := finToZMod mid
      have hterm :
          (alpha r)⁻¹ ^ row.val * (alpha r) ^ col.val =
            ((zetaSq p)⁻¹ ^ row.val * zetaSq p ^ col.val) *
              wK ^ (r * ((col.val : ZMod p) - (row.val : ZMod p))).val := by
        have hpow :
            (wK ^ r.val)⁻¹ ^ row.val * (wK ^ r.val) ^ col.val =
              wK ^ (r * ((col.val : ZMod p) - (row.val : ZMod p))).val := by
          have hinv : (wK ^ r.val)⁻¹ ^ row.val = wK ^ (r * (-(row.val : ZMod p))).val := by
            rw [inv_pow]
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_mul, ← pow_zmod_natCast hwKPrim.pow_eq_one (r.val * row.val)]
            have hmulCast : ((r.val * row.val : ℕ) : ZMod p) = r * (row.val : ZMod p) := by
              push_cast; simp
            rw [hmulCast, ← pow_zmod_add hwKPrim.pow_eq_one]
            simp
          have hpos : (wK ^ r.val) ^ col.val = wK ^ (r * (col.val : ZMod p)).val := by
            rw [← pow_mul, ← pow_zmod_natCast hwKPrim.pow_eq_one (r.val * col.val)]
            congr 2
            push_cast; simp
          rw [hinv, hpos, ← pow_zmod_add hwKPrim.pow_eq_one]
          congr 2
          ring
        dsimp only [alpha]
        rw [mul_inv, mul_pow, mul_pow]
        calc
          ((zetaSq p)⁻¹ ^ row.val * (wK ^ r.val)⁻¹ ^ row.val) *
              (zetaSq p ^ col.val * (wK ^ r.val) ^ col.val)
              = ((zetaSq p)⁻¹ ^ row.val * zetaSq p ^ col.val) *
                  ((wK ^ r.val)⁻¹ ^ row.val * (wK ^ r.val) ^ col.val) := by ring
          _ = ((zetaSq p)⁻¹ ^ row.val * zetaSq p ^ col.val) *
                wK ^ (r * ((col.val : ZMod p) - (row.val : ZMod p))).val := by rw [hpow]
      calc
        (alpha r)⁻¹ ^ row.val * ((p : CycSqField p)⁻¹ * (alpha r) ^ col.val)
            = (p : CycSqField p)⁻¹ * ((alpha r)⁻¹ ^ row.val * (alpha r) ^ col.val) := by ring
        _ = (p : CycSqField p)⁻¹ * ((zetaSq p)⁻¹ ^ row.val * zetaSq p ^ col.val) *
              wK ^ (r * ((col.val : ZMod p) - (row.val : ZMod p))).val := by
            rw [hterm]; ring
    rw [hsum, sum_pow_zmod_mul_eq hwKPrim]
    by_cases hrc : row = col
    · subst hrc
      simp only [sub_self, ↓reduceIte]
      have hzCancel : (zetaSq p)⁻¹ ^ row.val * zetaSq p ^ row.val = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hzetaNe, one_pow]
      rw [hzCancel, mul_one, inv_mul_cancel₀ hpNe]
    · have hne : (col.val : ZMod p) - (row.val : ZMod p) ≠ 0 := by
        intro heq
        have hcastEq : (col.val : ZMod p) = (row.val : ZMod p) := sub_eq_zero.1 heq
        have hvalEq : col.val = row.val := by
          have := congrArg ZMod.val hcastEq
          rwa [ZMod.val_natCast_of_lt col.isLt, ZMod.val_natCast_of_lt row.isLt] at this
        exact hrc (Fin.ext hvalEq.symm)
      simp [hrc, hne]
  have hWV : matW * matV = 1 := mul_eq_one_comm.1 hVW
  let matTK : Matrix (Fin p) (Fin p) (CycSqField p) := (matT p).map embInt
  let matUK : Matrix (Fin p) (Fin p) (CycSqField p) := (matU p).map embInt
  have hTV : matTK * matV = matV * Matrix.diagonal (fun col => alpha (finToZMod col)) := by
    refine Matrix.ext fun row col => ?_
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    dsimp only [matV]
    by_cases hrowZero : row.val = 0
    · have hpredLt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
      rw [Finset.sum_eq_single ⟨p - 1, hpredLt⟩]
      · have hne : row.val ≠ p - 1 + 1 := by omega
        have hwrap : row.val = 0 ∧ p - 1 + 1 = p := ⟨hrowZero, Nat.sub_add_cancel (Fact.out : p.Prime).pos⟩
        have htkVal : matTK row ⟨p - 1, hpredLt⟩ = wK := by
          simp only [matTK, Matrix.map_apply, matT]
          rw [ite_eq_right hne, ite_eq_left hwrap, hembOmega]
        rw [htkVal, hrowZero, pow_zero, one_mul, ← halphaPowP (finToZMod col)]
        have hneAlpha : alpha (finToZMod col) ≠ 0 := halphaNe (finToZMod col)
        have hpPow : alpha (finToZMod col) ^ p =
            alpha (finToZMod col) ^ (p - 1) * alpha (finToZMod col) := by
          rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
        rw [hpPow, mul_comm (alpha (finToZMod col) ^ (p - 1)), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hneAlpha, one_pow, mul_one]
      · intro mid _ hne
        have hmidValNe : mid.val ≠ p - 1 := fun h => hne (Fin.ext h)
        have hmidLt : mid.val < p := mid.isLt
        have hmidNe : mid.val + 1 ≠ p := by omega
        have hrowNe : row.val ≠ mid.val + 1 := by omega
        have htkZero : matTK row mid = 0 := by
          simp only [matTK, Matrix.map_apply, matT]
          rw [ite_eq_right hrowNe, ite_eq_right (fun h => hmidNe h.2), map_zero]
        rw [htkZero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hpredLt : row.val - 1 < p := by omega
      rw [Finset.sum_eq_single ⟨row.val - 1, hpredLt⟩]
      · have hstep : row.val = row.val - 1 + 1 := by omega
        have htkOne : matTK row ⟨row.val - 1, hpredLt⟩ = 1 := by
          simp only [matTK, Matrix.map_apply, matT]
          rw [ite_eq_left hstep, map_one]
        rw [htkOne, one_mul]
        have hneAlpha : alpha (finToZMod col) ≠ 0 := halphaNe (finToZMod col)
        conv_rhs => rw [hstep, pow_succ ((alpha (finToZMod col))⁻¹) (row.val - 1),
          mul_assoc, inv_mul_cancel₀ hneAlpha, mul_one]
      · intro mid _ hne
        have hmidValNe : mid.val ≠ row.val - 1 := fun h => hne (Fin.ext h)
        have hstep : row.val ≠ mid.val + 1 := by omega
        have htkZero : matTK row mid = 0 := by
          simp only [matTK, Matrix.map_apply, matT]
          rw [ite_eq_right hstep, ite_eq_right (fun h => hrowZero h.1), map_zero]
        rw [htkZero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let shiftMat : Matrix (Fin p) (Fin p) (CycSqField p) :=
    fun row col => if finToZMod row = finToZMod col - 1 then 1 else 0
  have hUV : matUK * matV = matV * shiftMat := by
    refine Matrix.ext fun row col => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs :
        ∑ mid : Fin p, matUK row mid * matV mid col =
          wK ^ row.val * (alpha (finToZMod col))⁻¹ ^ row.val := by
      rw [Finset.sum_eq_single row]
      · simp [matUK, matU, matV, hembOmega]
      · intro mid _ hne
        simp [matUK, matU, Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hrhs :
        ∑ mid : Fin p, matV row mid * shiftMat mid col =
          (alpha (finToZMod col - 1))⁻¹ ^ row.val := by
      rw [Finset.sum_eq_single (finToZMod.symm (finToZMod col - 1))]
      · simp [shiftMat, matV]
      · intro mid _ hne
        have hneq : finToZMod mid ≠ finToZMod col - 1 := by
          intro heq
          apply hne
          exact finToZMod.injective (by simpa using heq)
        simp [shiftMat, hneq]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hlhs, hrhs]
    conv_rhs => rw [halphaSubOne, mul_inv, inv_inv, mul_pow]
  have hTPowV : ∀ a : ℕ,
      matTK ^ a * matV = matV * Matrix.diagonal (fun col => alpha (finToZMod col) ^ a) := by
    intro a
    induction a with
    | zero => simp
    | succ k ih =>
        rw [pow_succ matTK k, Matrix.mul_assoc, hTV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
          Matrix.diagonal_mul_diagonal]
        congr 2
        ext col
        exact (pow_succ (alpha (finToZMod col)) k).symm
  have hUPowV : ∀ b : ℕ, matUK ^ b * matV = matV * shiftMat ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ k ih =>
        rw [pow_succ matUK k, Matrix.mul_assoc, hUV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
          pow_succ shiftMat k]
  have hshiftPow : ∀ b : ℕ, ∀ row col : Fin p,
      (shiftMat ^ b) row col = if finToZMod row = finToZMod col - (b : ZMod p) then 1 else 0 := by
    intro b
    induction b with
    | zero =>
        intro row col
        simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, sub_zero]
        by_cases hrc : row = col
        · subst hrc; simp
        · have hne : finToZMod row ≠ finToZMod col := fun h => hrc (finToZMod.injective h)
          simp [hrc, hne]
    | succ k ih =>
        intro row col
        rw [pow_succ shiftMat k, Matrix.mul_apply]
        rw [Finset.sum_eq_single (finToZMod.symm (finToZMod col - 1))]
        · rw [ih]
          simp only [shiftMat, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
          have heq : finToZMod col - 1 - (k : ZMod p) = finToZMod col - ((k + 1 : ℕ) : ZMod p) := by
            push_cast; ring
          rw [heq]
        · intro mid _ hne
          have hneq : finToZMod mid ≠ finToZMod col - 1 := by
            intro heq
            exact hne (finToZMod.injective (by simpa using heq))
          simp [shiftMat, hneq]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hconj :
      matW * ((degPRep F).map embInt) * matV =
        Matrix.reindex finToZMod.symm finToZMod.symm
          (Matrix.reindex (Equiv.neg (ZMod p)) (Equiv.neg (ZMod p)) (nonabBlock F (-1))) := by
    have hmapSum :
        (degPRep F).map embInt =
          ∑ g : MetacyclicGroup p, (F g : CycSqField p) • (matTK ^ g.fst.val * matUK ^ g.snd.val) := by
      unfold degPRep
      refine Matrix.ext fun row col => ?_
      simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul,
        map_mul, map_intCast]
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      change ((matT p ^ g.fst.val * matU p ^ g.snd.val).map embInt) row col =
        (matTK ^ g.fst.val * matUK ^ g.snd.val) row col
      rw [Matrix.map_mul, Matrix.map_pow, Matrix.map_pow]
    rw [hmapSum]
    have hmulSum :
        matW * (∑ g : MetacyclicGroup p, (F g : CycSqField p) • (matTK ^ g.fst.val * matUK ^ g.snd.val)) *
            matV =
          ∑ g : MetacyclicGroup p,
            (F g : CycSqField p) •
              (Matrix.diagonal (fun col => alpha (finToZMod col) ^ g.fst.val) *
                shiftMat ^ g.snd.val) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc
        matW * (matTK ^ g.fst.val * matUK ^ g.snd.val) * matV
            = matW * (matTK ^ g.fst.val * (matUK ^ g.snd.val * matV)) := by
                simp [Matrix.mul_assoc]
        _ = matW * (matTK ^ g.fst.val * (matV * shiftMat ^ g.snd.val)) := by
              rw [hUPowV]
        _ = matW * ((matTK ^ g.fst.val * matV) * shiftMat ^ g.snd.val) := by
              simp [Matrix.mul_assoc]
        _ = (matW * matV) *
              (Matrix.diagonal (fun col => alpha (finToZMod col) ^ g.fst.val) *
                shiftMat ^ g.snd.val) := by
              rw [hTPowV]; simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun col => alpha (finToZMod col) ^ g.fst.val) *
              shiftMat ^ g.snd.val := by
              rw [hWV, Matrix.one_mul]
    rw [hmulSum]
    refine Matrix.ext fun row col => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      hshiftPow, mul_ite, mul_one, mul_zero, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, nonabBlock]
    change ∑ g : MetacyclicGroup p,
        (if finToZMod row = finToZMod col - (g.snd.val : ZMod p) then
          (F g : CycSqField p) * alpha (finToZMod row) ^ g.fst.val
        else 0) =
      ∑ d : ZMod (p ^ 2),
        (F ⟨d, -finToZMod row - -finToZMod col⟩ : CycSqField p) *
          zetaSq p ^ (-((-1 : (ZMod (p ^ 2))ˣ) * MetacyclicGroup.twist p (- -finToZMod row) * d)).val
    rw [← (MetacyclicGroup.toProdEquiv p).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (finToZMod col - finToZMod row)]
    · have hcond : finToZMod row = finToZMod col - ((finToZMod col - finToZMod row).val : ZMod p) := by
        rw [ZMod.natCast_zmod_val]; ring
      change (if finToZMod row = finToZMod col - ((finToZMod col - finToZMod row).val : ZMod p) then
          (F ⟨d, finToZMod col - finToZMod row⟩ : CycSqField p) * alpha (finToZMod row) ^ d.val
        else 0) = _
      rw [ite_eq_left hcond, halphaEq]
      congr 1
      · congr 2
        refine MetacyclicGroup.ext rfl ?_
        ring
      · rw [← pow_zmod_mul (zetaSq_isPrimitiveRoot p).pow_eq_one]
        congr 2
        simp
    · intro b _ hne
      have hnot : finToZMod row ≠ finToZMod col - (b.val : ZMod p) := by
        rw [ZMod.natCast_zmod_val]
        intro heq
        apply hne
        have hadd : b + finToZMod row = finToZMod col := (eq_add_of_sub_eq' heq.symm).symm
        exact eq_sub_of_add_eq hadd
      change (if finToZMod row = finToZMod col - (b.val : ZMod p) then
          (F ⟨d, b⟩ : CycSqField p) * alpha (finToZMod row) ^ d.val
        else 0) = 0
      rw [ite_eq_right hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdetConj :
      Matrix.det (matW * ((degPRep F).map embInt) * matV) =
        Matrix.det ((degPRep F).map embInt) := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det matW), mul_assoc, ← Matrix.det_mul,
      hWV, Matrix.det_one, mul_one]
  calc
    Matrix.det (nonabBlock F (-1))
        = Matrix.det (Matrix.reindex finToZMod.symm finToZMod.symm
            (Matrix.reindex (Equiv.neg (ZMod p)) (Equiv.neg (ZMod p)) (nonabBlock F (-1)))) := by
            rw [Matrix.det_reindex_self, Matrix.det_reindex_self]
    _ = Matrix.det (matW * ((degPRep F).map embInt) * matV) := by rw [← hconj]
    _ = Matrix.det ((degPRep F).map embInt) := hdetConj
    _ = embInt (Matrix.det (degPRep F)) := (RingHom.map_det embInt (degPRep F)).symm
    _ = embedCyc p (deltaVal F : CycField p) := rfl

/-- Galois conjugation relates `det (nonabBlock F w)` to `det (nonabBlock F (-1))`. -/
theorem det_nonabBlock {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ) (w : (ZMod (p ^ 2))ˣ) :
    Matrix.det (nonabBlock F w) =
      embedCyc p ((cycGalEquiv p).symm (unitsModP p (-w)) (deltaVal F : CycField p)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  let tau : CycSqField p →+* CycSqField p := ((cycSqGalEquiv p).symm (-w)).toRingHom
  have htauZeta : tau (zetaSq p) = zetaSq p ^ (-w : ZMod (p ^ 2)).val :=
    cycSqGalEquiv_symm_apply_zetaSq p (-w)
  have hmap : nonabBlock F w = (nonabBlock F (-1)).map tau := by
    refine Matrix.ext fun row col => ?_
    simp only [nonabBlock, Matrix.map_apply, map_sum, map_mul, map_intCast, map_pow, htauZeta]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    rw [← pow_zmod_mul (zetaSq_isPrimitiveRoot p).pow_eq_one]
    congr 2
    simp [mul_assoc]
  rw [hmap]
  change (tau.mapMatrix (nonabBlock F (-1))).det = _
  rw [← RingHom.map_det]
  change (cycSqGalEquiv p).symm (-w) (Matrix.det (nonabBlock F (-1))) = _
  rw [det_nonabBlock_neg_one, cycSqGalEquiv_symm_comp_embedCyc]

/-- **Frobenius Factorization** for the metacyclic group `C_{p^2} ⋊ C_p` in `ℤ`:
`groupDet F = aug F * (∏ L : LineP p, Nm(charLineVal F L)) * Nm(deltaVal F)^p`. -/
theorem frobenius_factorization {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ) :
    groupDet F =
      aug F * (∏ line : LineP p, Algebra.norm ℤ (charLineVal F line)) *
        (Algebra.norm ℤ (deltaVal F)) ^ p := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have hpSqNe : ((p ^ 2 : ℕ) : CycSqField p) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  apply Int.cast_injective (α := CycSqField p)
  -- Step 1: map groupMatrix into CycSqField p and reindex to ZMod (p^2) × ZMod p
  let matK : Matrix (ZMod (p ^ 2) × ZMod p) (ZMod (p ^ 2) × ZMod p) (CycSqField p) :=
    Matrix.reindex (MetacyclicGroup.toProdEquiv p) (MetacyclicGroup.toProdEquiv p)
      ((groupMatrix F).map (Int.castRingHom (CycSqField p)))
  have hdetMatK : (groupDet F : CycSqField p) = Matrix.det matK := by
    unfold groupDet matK
    rw [Matrix.det_reindex_self]
    change Int.castRingHom (CycSqField p) (Matrix.det (groupMatrix F)) =
      Matrix.det ((Int.castRingHom (CycSqField p)).mapMatrix (groupMatrix F))
    rw [RingHom.map_det]
  -- Step 2: 1D DFT along ZMod (p^2)
  let matP : Matrix (ZMod (p ^ 2) × ZMod p) (ZMod (p ^ 2) × ZMod p) (CycSqField p) :=
    fun row col => if row.2 = col.2 then zetaSq p ^ (-(row.1 * col.1)).val else 0
  let matQ : Matrix (ZMod (p ^ 2) × ZMod p) (ZMod (p ^ 2) × ZMod p) (CycSqField p) :=
    fun row col =>
      if row.2 = col.2 then ((p ^ 2 : ℕ) : CycSqField p)⁻¹ * zetaSq p ^ (col.1 * row.1).val else 0
  have hPQ : matP * matQ = 1 := by
    refine Matrix.ext fun row col => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hsnd : row.2 = col.2
    · have hsum :
          ∑ mid : ZMod (p ^ 2) × ZMod p, matP row mid * matQ mid col =
            ((p ^ 2 : ℕ) : CycSqField p)⁻¹ *
              ∑ a : ZMod (p ^ 2), zetaSq p ^ (a * (col.1 - row.1)).val := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single row.2]
        · simp only [matP, matQ, hsnd, ↓reduceIte]
          rw [← mul_assoc, mul_comm (zetaSq p ^ (-(row.1 * a)).val), mul_assoc,
            ← pow_zmod_add (zetaSq_isPrimitiveRoot p).pow_eq_one]
          congr 2
          have hring : -(row.1 * a) + col.1 * a = a * (col.1 - row.1) := by ring
          rw [hring]
        · intro b _ hne
          simp [matP, Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, sum_pow_zmod_mul_eq (zetaSq_isPrimitiveRoot p)]
      by_cases hfst : row.1 = col.1
      · have heq : row = col := Prod.ext hfst hsnd
        rw [ite_eq_left heq, hfst, sub_self, ite_eq_left rfl, inv_mul_cancel₀ hpSqNe]
      · have hne : row ≠ col := fun h => hfst (congrArg Prod.fst h)
        have hsubNe : col.1 - row.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hfst)
        simp [hne, hsubNe]
    · have hne : row ≠ col := fun h => hsnd (congrArg Prod.snd h)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun mid _ => ?_
      by_cases hmid : row.2 = mid.2
      · have hmidNe : mid.2 ≠ col.2 := by rw [← hmid]; exact hsnd
        simp [matQ, hmidNe]
      · simp [matP, hmid]
  have hBEntry : ∀ row col : ZMod (p ^ 2) × ZMod p,
      (matP * matK * matQ) row col =
        if col.1 = row.1 * MetacyclicGroup.twist p (row.2 - col.2) then
          ∑ d : ZMod (p ^ 2), (F ⟨d, row.2 - col.2⟩ : CycSqField p) *
            zetaSq p ^ (-(row.1 * d)).val
        else 0 := by
    intro row col
    rw [Matrix.mul_apply]
    have hstep :
        ∑ mid : ZMod (p ^ 2) × ZMod p, (matP * matK) row mid * matQ mid col =
          ((p ^ 2 : ℕ) : CycSqField p)⁻¹ *
            ∑ c : ZMod (p ^ 2), ∑ a : ZMod (p ^ 2),
              zetaSq p ^ (-(row.1 * a)).val *
                (F ⟨a - MetacyclicGroup.twist p (row.2 - col.2) * c, row.2 - col.2⟩ : CycSqField p) *
                zetaSq p ^ (col.1 * c).val := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single col.2]
      · simp only [matQ, ↓reduceIte, Matrix.mul_apply]
        rw [Fintype.sum_prod_type]
        have hinner :
            ∑ a : ZMod (p ^ 2), ∑ b : ZMod p, matP row (a, b) * matK (a, b) (c, col.2) =
              ∑ a : ZMod (p ^ 2),
                zetaSq p ^ (-(row.1 * a)).val *
                  (F ⟨a - MetacyclicGroup.twist p (row.2 - col.2) * c, row.2 - col.2⟩ :
                    CycSqField p) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single row.2]
          · simp [matP, matK, groupMatrix, MetacyclicGroup.toProdEquiv,
              MetacyclicGroup.mul_inv_eq]
          · intro b _ hne
            simp [matP, Ne.symm hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hinner, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      · intro b _ hne
        simp [matQ, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hstep]
    have hreindex :
        ∑ c : ZMod (p ^ 2), ∑ a : ZMod (p ^ 2),
            zetaSq p ^ (-(row.1 * a)).val *
              (F ⟨a - MetacyclicGroup.twist p (row.2 - col.2) * c, row.2 - col.2⟩ : CycSqField p) *
              zetaSq p ^ (col.1 * c).val =
          (∑ d : ZMod (p ^ 2),
            (F ⟨d, row.2 - col.2⟩ : CycSqField p) * zetaSq p ^ (-(row.1 * d)).val) *
          (∑ c : ZMod (p ^ 2),
            zetaSq p ^ (c * (col.1 - row.1 * MetacyclicGroup.twist p (row.2 - col.2))).val) := by
      have hshift : ∀ c : ZMod (p ^ 2),
          ∑ a : ZMod (p ^ 2),
              zetaSq p ^ (-(row.1 * a)).val *
                (F ⟨a - MetacyclicGroup.twist p (row.2 - col.2) * c, row.2 - col.2⟩ : CycSqField p) *
                zetaSq p ^ (col.1 * c).val =
            ∑ d : ZMod (p ^ 2),
              (F ⟨d, row.2 - col.2⟩ : CycSqField p) * zetaSq p ^ (-(row.1 * d)).val *
                zetaSq p ^ (c * (col.1 - row.1 * MetacyclicGroup.twist p (row.2 - col.2))).val := by
        intro c
        rw [← Equiv.sum_comp (Equiv.addRight (MetacyclicGroup.twist p (row.2 - col.2) * c))]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        have hpowEq :
            zetaSq p ^ (-(row.1 * (d + MetacyclicGroup.twist p (row.2 - col.2) * c))).val *
                zetaSq p ^ (col.1 * c).val =
              zetaSq p ^ (-(row.1 * d)).val *
                zetaSq p ^ (c * (col.1 - row.1 * MetacyclicGroup.twist p (row.2 - col.2))).val := by
          rw [← pow_zmod_add (zetaSq_isPrimitiveRoot p).pow_eq_one,
            ← pow_zmod_add (zetaSq_isPrimitiveRoot p).pow_eq_one]
          congr 2
          ring
        calc
          zetaSq p ^ (-(row.1 * (d + MetacyclicGroup.twist p (row.2 - col.2) * c))).val *
              (F ⟨d, row.2 - col.2⟩ : CycSqField p) * zetaSq p ^ (col.1 * c).val
              = (F ⟨d, row.2 - col.2⟩ : CycSqField p) *
                  (zetaSq p ^ (-(row.1 * (d + MetacyclicGroup.twist p (row.2 - col.2) * c))).val *
                    zetaSq p ^ (col.1 * c).val) := by ring
          _ = (F ⟨d, row.2 - col.2⟩ : CycSqField p) * zetaSq p ^ (-(row.1 * d)).val *
                zetaSq p ^ (c * (col.1 - row.1 * MetacyclicGroup.twist p (row.2 - col.2))).val := by
              rw [hpowEq]; ring
      simp_rw [hshift]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    rw [hreindex, sum_pow_zmod_mul_eq (zetaSq_isPrimitiveRoot p)]
    by_cases hcond : col.1 = row.1 * MetacyclicGroup.twist p (row.2 - col.2)
    · rw [ite_eq_left hcond, hcond, sub_self, ite_eq_left rfl]
      rw [mul_comm (((p ^ 2 : ℕ) : CycSqField p)⁻¹), mul_assoc, mul_inv_cancel₀ hpSqNe, mul_one]
    · have hsubNe : col.1 - row.1 * MetacyclicGroup.twist p (row.2 - col.2) ≠ 0 :=
        sub_ne_zero.2 hcond
      rw [ite_eq_right hcond, ite_eq_right hsubNe, mul_zero, mul_zero]
  -- Step 3: Reindex `matB = matP * matK * matQ` by `splitIndexEquiv` into two blocks
  set matB := matP * matK * matQ with hmatB
  have hdetB : Matrix.det matK = Matrix.det matB := by
    rw [hmatB, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det matP), mul_assoc,
      ← Matrix.det_mul, hPQ, Matrix.det_one, mul_one]
  let matS := Matrix.reindex (splitIndexEquiv p).symm (splitIndexEquiv p).symm matB
  have hdetS : Matrix.det matB = Matrix.det matS := (Matrix.det_reindex_self _ matB).symm
  have hblocks :
      matS = Matrix.fromBlocks
        (Matrix.blockDiagonal (abBlock F))
        0
        0
        (Matrix.blockDiagonal (nonabBlock F)) := by
    refine Matrix.ext fun row col => ?_
    cases row with
    | inl pairRow =>
        cases col with
        | inl pairCol =>
            simp only [matS, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              splitIndexEquiv, Equiv.coe_fn_mk, hBEntry, Matrix.fromBlocks_apply₁₁,
              Matrix.blockDiagonal_apply, abBlock]
            rw [p_mul_twist_eq]
            have hiff :
                ((p : ZMod (p ^ 2)) * (pairCol.2.val : ZMod (p ^ 2)) =
                    (p : ZMod (p ^ 2)) * (pairRow.2.val : ZMod (p ^ 2))) ↔
                  pairRow.2 = pairCol.2 := by
              constructor
              · intro heq
                have hltCol : p * pairCol.2.val < p ^ 2 := by
                  calc
                    p * pairCol.2.val < p * p :=
                      Nat.mul_lt_mul_of_pos_left pairCol.2.val_lt (Fact.out : p.Prime).pos
                    _ = p ^ 2 := (pow_two p).symm
                have hltRow : p * pairRow.2.val < p ^ 2 := by
                  calc
                    p * pairRow.2.val < p * p :=
                      Nat.mul_lt_mul_of_pos_left pairRow.2.val_lt (Fact.out : p.Prime).pos
                    _ = p ^ 2 := (pow_two p).symm
                have hvalEq : p * pairCol.2.val = p * pairRow.2.val := by
                  have hcastCol :
                      (p : ZMod (p ^ 2)) * (pairCol.2.val : ZMod (p ^ 2)) =
                        ((p * pairCol.2.val : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
                  have hcastRow :
                      (p : ZMod (p ^ 2)) * (pairRow.2.val : ZMod (p ^ 2)) =
                        ((p * pairRow.2.val : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
                  rw [hcastCol, hcastRow] at heq
                  have := congrArg ZMod.val heq
                  rwa [ZMod.val_natCast_of_lt hltCol, ZMod.val_natCast_of_lt hltRow] at this
                exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hvalEq.symm)
              · intro heq; rw [heq]
            by_cases hsame : pairRow.2 = pairCol.2
            · rw [ite_eq_left (hiff.2 hsame), ite_eq_left hsame]
            · rw [ite_eq_right (mt hiff.1 hsame), ite_eq_right hsame]
        | inr pairCol =>
            simp only [matS, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              splitIndexEquiv, Equiv.coe_fn_mk, hBEntry, Matrix.fromBlocks_apply₁₂,
              Matrix.zero_apply]
            rw [p_mul_twist_eq]
            have hne :
                (pairCol.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairCol.1) ≠
                  (p : ZMod (p ^ 2)) * (pairRow.2.val : ZMod (p ^ 2)) := by
              intro heq
              have hunit : IsUnit ((pairCol.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairCol.1)) :=
                pairCol.2.isUnit.mul (twistUnit p (-pairCol.1)).isUnit
              rw [heq] at hunit
              have hpUnit : IsUnit (p : ZMod (p ^ 2)) := isUnit_of_mul_isUnit_left hunit
              have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
                have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
                simpa [pow_two, Nat.cast_mul] using hcast
              have hpZero : (p : ZMod (p ^ 2)) = 0 := hpUnit.mul_left_eq_zero.1 hpSq
              have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 hpZero
              have hle : p ^ 2 ≤ p := Nat.le_of_dvd (Fact.out : p.Prime).pos hdvd
              have hlt : p < p ^ 2 := by
                calc
                  p = p * 1 := (mul_one p).symm
                  _ < p * p := Nat.mul_lt_mul_of_pos_left (Fact.out : p.Prime).one_lt (Fact.out : p.Prime).pos
                  _ = p ^ 2 := (pow_two p).symm
              exact absurd hle (not_le_of_gt hlt)
            rw [ite_eq_right hne]
    | inr pairRow =>
        cases col with
        | inl pairCol =>
            simp only [matS, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              splitIndexEquiv, Equiv.coe_fn_mk, hBEntry, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply]
            have hne :
                (p : ZMod (p ^ 2)) * (pairCol.2.val : ZMod (p ^ 2)) ≠
                  (pairRow.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairRow.1) *
                    MetacyclicGroup.twist p (pairRow.1 - pairCol.1) := by
              intro heq
              have hunit :
                  IsUnit ((pairRow.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairRow.1) *
                    MetacyclicGroup.twist p (pairRow.1 - pairCol.1)) :=
                (pairRow.2.isUnit.mul (twistUnit p (-pairRow.1)).isUnit).mul
                  (twistUnit p (pairRow.1 - pairCol.1)).isUnit
              rw [← heq] at hunit
              have hpUnit : IsUnit (p : ZMod (p ^ 2)) := isUnit_of_mul_isUnit_left hunit
              have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
                have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
                simpa [pow_two, Nat.cast_mul] using hcast
              have hpZero : (p : ZMod (p ^ 2)) = 0 := hpUnit.mul_left_eq_zero.1 hpSq
              have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).1 hpZero
              have hle : p ^ 2 ≤ p := Nat.le_of_dvd (Fact.out : p.Prime).pos hdvd
              have hlt : p < p ^ 2 := by
                calc
                  p = p * 1 := (mul_one p).symm
                  _ < p * p := Nat.mul_lt_mul_of_pos_left (Fact.out : p.Prime).one_lt (Fact.out : p.Prime).pos
                  _ = p ^ 2 := (pow_two p).symm
              exact absurd hle (not_le_of_gt hlt)
            rw [ite_eq_right hne]
        | inr pairCol =>
            simp only [matS, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              splitIndexEquiv, Equiv.coe_fn_mk, hBEntry, Matrix.fromBlocks_apply₂₂,
              Matrix.blockDiagonal_apply, nonabBlock]
            have hsimpTwist :
                (pairRow.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairRow.1) *
                    MetacyclicGroup.twist p (pairRow.1 - pairCol.1) =
                  (pairRow.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairCol.1) := by
              rw [mul_assoc, ← MetacyclicGroup.twist_add]
              congr 2
              ring
            rw [hsimpTwist]
            have hiff :
                ((pairCol.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairCol.1) =
                    (pairRow.2 : ZMod (p ^ 2)) * MetacyclicGroup.twist p (-pairCol.1)) ↔
                  pairRow.2 = pairCol.2 := by
              constructor
              · intro heq
                have hmul := congrArg (· * MetacyclicGroup.twist p pairCol.1) heq
                simp only [mul_assoc, MetacyclicGroup.twist_neg_mul, mul_one] at hmul
                exact Units.ext hmul.symm
              · intro heq; rw [heq]
            by_cases hsame : pairRow.2 = pairCol.2
            · rw [ite_eq_left (hiff.2 hsame), ite_eq_left hsame]
            · rw [ite_eq_right (mt hiff.1 hsame), ite_eq_right hsame]
  -- Step 4: Evaluate both block determinants
  have hdetAb :
      Matrix.det (Matrix.blockDiagonal (abBlock F)) =
        (aug F : CycSqField p) *
          ∏ line : LineP p, ((Algebra.norm ℤ (charLineVal F line) : ℤ) : CycSqField p) := by
    rw [Matrix.det_blockDiagonal]
    simp_rw [det_abBlock]
    have hprodNeg :
        ∏ m : ZMod p, ∏ n : ZMod p, embedCyc p (charVal F (-m) (-n) : CycField p) =
          ∏ pair : ZMod p × ZMod p, embedCyc p (charVal F pair.1 pair.2 : CycField p) := by
      rw [← Fintype.prod_prod_type' (fun m n => embedCyc p (charVal F (-m) (-n) : CycField p))]
      exact (Equiv.prodCongr (Equiv.neg (ZMod p)) (Equiv.neg (ZMod p))).prod_comp
        (fun pair => embedCyc p (charVal F pair.1 pair.2 : CycField p))
    rw [hprodNeg]
    have hsplit :
        ∏ pair : ZMod p × ZMod p, embedCyc p (charVal F pair.1 pair.2 : CycField p) =
          embedCyc p (charVal F 0 0 : CycField p) *
            ∏ nz : { pair : ZMod p × ZMod p // pair ≠ (0, 0) },
              embedCyc p (charVal F nz.1.1 nz.1.2 : CycField p) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((0 : ZMod p), (0 : ZMod p)))]
      congr 1
      rw [Finset.prod_subtype (Finset.univ.erase ((0 : ZMod p), (0 : ZMod p)))]
      intro pair; simp
    rw [hsplit, charVal_zero_zero, ← (LineP.prodUnitsEquivNonzero p).prod_comp,
      Fintype.prod_prod_type]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun line _ => ?_
      have hnorm := congrArg (embedCyc p) (norm_charLineVal_coe F line)
      simp only [map_intCast, map_prod] at hnorm
      exact hnorm.symm
  have hdetNonab :
      Matrix.det (Matrix.blockDiagonal (nonabBlock F)) =
        ((Algebra.norm ℤ (deltaVal F) : ℤ) : CycSqField p) ^ p := by
    rw [Matrix.det_blockDiagonal]
    simp_rw [det_nonabBlock]
    have hnegProd :
        ∏ w : (ZMod (p ^ 2))ˣ,
            embedCyc p ((cycGalEquiv p).symm (unitsModP p (-w)) (deltaVal F : CycField p)) =
          ∏ u : (ZMod (p ^ 2))ˣ,
            embedCyc p ((cycGalEquiv p).symm (unitsModP p u) (deltaVal F : CycField p)) :=
      Fintype.prod_equiv (Equiv.neg (ZMod (p ^ 2))ˣ) _ _ (fun _ => rfl)
    rw [hnegProd]
    rw [prod_over_unitsSq_via_unitsModP
      (fun a => embedCyc p ((cycGalEquiv p).symm a (deltaVal F : CycField p)))]
    congr 1
    rw [← map_prod]
    have hprodGal :
        ∏ x : (ZMod p)ˣ, (cycGalEquiv p).symm x (deltaVal F : CycField p) =
          ∏ σ : CycField p ≃ₐ[ℚ] CycField p, σ (deltaVal F : CycField p) :=
      Fintype.prod_equiv (cycGalEquiv p).symm.toEquiv _ _ (fun _ => rfl)
    rw [hprodGal, ← Algebra.norm_eq_prod_automorphisms, ← Algebra.coe_norm_int]
    simp
  rw [hdetMatK, hdetB, hdetS, hblocks, Matrix.det_fromBlocks_zero₂₁, hdetAb, hdetNonab]
  push_cast
  rfl

end MetacyclicGroupDeterminants
