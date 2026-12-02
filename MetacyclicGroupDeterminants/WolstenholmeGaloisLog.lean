module

public import MetacyclicGroupDeterminants.NewtonTraceCongruence
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Trace.Basic

/-!
# Wolstenholme Trace Divisibility and Kronecker Unit Trace Vanishing

For primes `p ≥ 5` (and odd primes `p` where noted), we work purely inside the `p`-th cyclotomic
ring of integers `CycInt p = ℤ[ω]` with uniformizer `π = piElem p = 1 - ω`:
1. **Wolstenholme's theorem** (`wolstenholme_choose_two_mul`):
   `p^3 ∣ (choose (2 * p) p - 2)` for every prime `p ≥ 5`.
2. **Exact trace formulas and `p`-power divisibility** in `CycInt p`:
   * `trace_omega_pow`: `Tr(ω^k) = p - 1` if `p ∣ k` and `-1` otherwise;
   * `trace_piElem_pow`: `Tr(π^n) = p * ∑_{p ∣ k} (-1)^k * choose n k` for `n ≥ 1`;
   * `trace_piElem_pow_pred`: `Tr(π^(p-1)) = p`;
   * `trace_piElem_pow_prime`: `Tr(π^p) = 0` for odd `p`;
   * `p_pow_four_dvd_trace_piElem_sq_mul_pow`: `p^4 ∣ Tr((π^2 * γ)^p)` for all `γ : CycInt p`
     and every prime `p ≥ 5`.
3. **Kronecker unit trace vanishing** (`trace_piElem_mul_unit_pow_eq_zero`):
   for every odd prime `p` and every global unit `ε : CycInt p` (`IsUnit ε`),
   `Tr((π * ε)^p) = 0` identically in `ℤ`!
4. **Boundary unit-shift contradiction** (`p_dvd_of_piElem_pow_prime_dvd_unit_shift`):
   if `p ≥ 5` is prime, `η, ηInf : CycInt p` are global units, `r : ℤ`, and
   `π^p ∣ π * η - (π * ηInf - p * r)`, then `p ∣ r`.
-/

set_option autoImplicit false

@[expose] public section

namespace MetacyclicGroupDeterminants

open scoped BigOperators NumberField

/-! ### Wolstenholme's theorem for primes `p ≥ 5` -/

/-- `choose (p - 1) m ≡ (-1)^m (mod p)` for `m < p`. -/
theorem choose_pred_cast_zmod {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : m < p) :
    ((Nat.choose (p - 1) m : ℕ) : ZMod p) = (-1 : ZMod p) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hkLt : k < p := Nat.lt_of_succ_lt hm
      have hpascal : Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) = Nat.choose p (k + 1) := by
        have hpEq : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm
        conv_rhs => rw [hpEq]
        exact (Nat.choose_succ_succ (p - 1) k).symm
      have hdvd : p ∣ Nat.choose p (k + 1) :=
        Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (Nat.succ_ne_zero k) hm
      have hzero : ((Nat.choose p (k + 1) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).2 hdvd
      have hsum :
          ((Nat.choose (p - 1) k : ℕ) : ZMod p) + ((Nat.choose (p - 1) (k + 1) : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hpascal, hzero]
      rw [ih hkLt] at hsum
      have hneg : ((Nat.choose (p - 1) (k + 1) : ℕ) : ZMod p) = -((-1 : ZMod p) ^ k) :=
        eq_neg_of_add_eq_zero_right hsum
      rw [hneg, pow_succ]
      ring

/-- Sum of squares over `(ZMod p)ˣ` vanishes for prime `p ≥ 5`. -/
theorem sum_units_sq_zmod_eq_zero {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p) :
    ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ 2) = 0 := by
  have htwoNe : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 hz
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hthreeNe : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 hz
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  let twoUnit : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) htwoNe
  set total : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ 2
  have hscale : (4 : ZMod p) * total = total := by
    dsimp only [total]
    rw [Finset.mul_sum]
    have hmul :
        ∑ u : (ZMod p)ˣ, (4 : ZMod p) * (u : ZMod p) ^ 2 =
          ∑ u : (ZMod p)ˣ, ((twoUnit * u : (ZMod p)ˣ) : ZMod p) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Units.val_mul, twoUnit, Units.val_mk0, mul_pow]
      ring
    rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft twoUnit) _ _ (fun _ => rfl)
  have hthreeMul : (3 : ZMod p) * total = 0 := by
    calc
      (3 : ZMod p) * total = (4 : ZMod p) * total - total := by ring
      _ = total - total := by rw [hscale]
      _ = 0 := sub_self total
  exact (mul_eq_zero.1 hthreeMul).resolve_left hthreeNe

/-- **Wolstenholme's theorem**: for every prime `p ≥ 5`, `p^3 ∣ choose (2 * p) p - 2`. -/
theorem wolstenholme_choose_two_mul {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p) :
    (p : ℤ) ^ 3 ∣ (Nat.choose (2 * p) p : ℤ) - 2 := by
  have hpPos : 0 < p := (Fact.out : p.Prime).pos
  have hvand : Nat.choose (2 * p) p = ∑ k ∈ Finset.range (p + 1), (Nat.choose p k) ^ 2 := by
    have hsum :
        Nat.choose (p + p) p = ∑ k ∈ Finset.range (p + 1), Nat.choose p k * Nat.choose p (p - k) := by
      rw [Nat.add_choose_eq]
      refine Finset.sum_nbij' (fun pair => pair.1) (fun k => (k, p - k)) ?_ ?_ ?_ ?_ ?_
      · intro pair hpair
        simp only [Finset.mem_antidiagonal, Finset.mem_range] at hpair ⊢
        omega
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_antidiagonal] at hk ⊢
        omega
      · intro pair hpair
        simp only [Finset.mem_antidiagonal] at hpair
        ext <;> omega
      · intro k _; rfl
      · intro pair hpair
        simp only [Finset.mem_antidiagonal] at hpair
        have hsnd : pair.2 = p - pair.1 := by omega
        rw [hsnd]
    rw [two_mul, hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_symm (Nat.le_of_lt_succ hk), pow_two]
  have hpeel :
      (Nat.choose (2 * p) p : ℤ) - 2 = ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℤ) ^ 2 := by
    rw [hvand, Finset.sum_range_succ, Nat.choose_self, one_pow]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hzeroNot : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
    rw [hrange, Finset.sum_insert hzeroNot, Nat.choose_zero_right, one_pow]
    push_cast
    ring
  have hquot : ∀ k ∈ Finset.Ico 1 p,
      (Nat.choose p k : ℤ) = (p : ℤ) * ((Nat.choose p k / p : ℕ) : ℤ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hdvd : p ∣ Nat.choose p k :=
      Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (Nat.ne_of_gt hk.1) hk.2
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hfactor :
      (Nat.choose (2 * p) p : ℤ) - 2 =
        (p : ℤ) ^ 2 * ∑ k ∈ Finset.Ico 1 p, ((Nat.choose p k / p : ℕ) : ℤ) ^ 2 := by
    rw [hpeel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hquot k hk, mul_pow]
  rw [hfactor]
  have hpDvdSum : (p : ℤ) ∣ ∑ k ∈ Finset.Ico 1 p, ((Nat.choose p k / p : ℕ) : ℤ) ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sum, Int.cast_pow, Int.cast_natCast]
    have hterm : ∀ k ∈ Finset.Ico 1 p,
        ((Nat.choose p k / p : ℕ) : ZMod p) ^ 2 = ((k : ZMod p)⁻¹) ^ 2 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hkNe : (k : ZMod p) ≠ 0 := by
        intro hz
        have hdvd := (ZMod.natCast_eq_zero_iff k p).1 hz
        exact absurd (Nat.le_of_dvd hk.1 hdvd) (not_le_of_gt hk.2)
      have hmulId : k * Nat.choose p k = p * Nat.choose (p - 1) (k - 1) := by
        have hsucc := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
        have hpEq : p - 1 + 1 = p := Nat.sub_add_cancel hpPos
        have hkEq : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
        rw [hpEq, hkEq] at hsucc
        linarith
      have hdvd : p ∣ Nat.choose p k :=
        Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (Nat.ne_of_gt hk.1) hk.2
      have hmulQuot : k * (Nat.choose p k / p) = Nat.choose (p - 1) (k - 1) := by
        apply Nat.eq_of_mul_eq_mul_left hpPos
        calc
          p * (k * (Nat.choose p k / p)) = k * (p * (Nat.choose p k / p)) := by ring
          _ = k * Nat.choose p k := by rw [Nat.mul_div_cancel' hdvd]
          _ = p * Nat.choose (p - 1) (k - 1) := hmulId
      have hmod : (k : ZMod p) * ((Nat.choose p k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
        rw [← Nat.cast_mul, hmulQuot, choose_pred_cast_zmod (k - 1) (by omega)]
      have hsq : (k : ZMod p) ^ 2 * ((Nat.choose p k / p : ℕ) : ZMod p) ^ 2 = 1 := by
        rw [← mul_pow, hmod, ← pow_mul, mul_comm (k - 1) 2, pow_mul, neg_one_sq, one_pow]
      have hinv : ((Nat.choose p k / p : ℕ) : ZMod p) ^ 2 = ((k : ZMod p) ^ 2)⁻¹ :=
        eq_inv_of_mul_eq_one_right hsq
      rw [hinv, inv_pow]
    rw [Finset.sum_congr rfl hterm]
    -- Reindex `k ∈ Ico 1 p` with `u : (ZMod p)ˣ` via `u ↦ u⁻¹`!
    have hbij : ∑ k ∈ Finset.Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 =
        ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ 2) := by
      refine Finset.sum_nbij'
        (fun k => if hk : (k : ZMod p) ≠ 0 then (Units.mk0 (k : ZMod p) hk)⁻¹ else 1)
        (fun u => (u⁻¹ : (ZMod p)ˣ).val.val) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _
        rw [Finset.mem_Ico]
        have hne : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := (u⁻¹).ne_zero
        have hpos : 0 < ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val :=
          Nat.pos_of_ne_zero fun hz => hne ((ZMod.val_eq_zero _).1 hz)
        exact ⟨hpos, ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val_lt⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hkNe : (k : ZMod p) ≠ 0 := by
          intro hz
          exact absurd (Nat.le_of_dvd hk.1 ((ZMod.natCast_eq_zero_iff k p).1 hz)) (not_le_of_gt hk.2)
        simp only [dite_eq_left hkNe, inv_inv, Units.val_mk0, ZMod.val_natCast_of_lt hk.2]
      · intro u _
        have hval : (((u⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod p) = ((u⁻¹ : (ZMod p)ˣ) : ZMod p) :=
          ZMod.natCast_zmod_val _
        have hne : (((u⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod p) ≠ 0 := by
          rw [hval]; exact (u⁻¹).ne_zero
        rw [dite_eq_left hne]
        apply Units.ext
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, hval, Units.val_inv_eq_inv_val, inv_inv]
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hkNe : (k : ZMod p) ≠ 0 := by
          intro hz
          exact absurd (Nat.le_of_dvd hk.1 ((ZMod.natCast_eq_zero_iff k p).1 hz)) (not_le_of_gt hk.2)
        rw [dite_eq_left hkNe, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [hbij]
    exact sum_units_sq_zmod_eq_zero hpGe
  rcases hpDvdSum with ⟨quot, hquot⟩
  rw [hquot]
  refine ⟨quot, by ring⟩

/-! ### Exact trace formulas in `CycInt p` -/

theorem trace_omega_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Algebra.trace ℤ (CycInt p) (omega p ^ k) = if p ∣ k then (p - 1 : ℤ) else -1 := by
  apply Int.cast_injective (α := CycField p)
  have htrInt :
      ((Algebra.trace ℤ (CycInt p) (omega p ^ k) : ℤ) : ℚ) =
        Algebra.trace ℚ (CycField p) ((omega p ^ k : CycInt p) : CycField p) :=
    Algebra.coe_trace_int (omega p ^ k)
  have hcast :
      ((Algebra.trace ℤ (CycInt p) (omega p ^ k) : ℤ) : CycField p) =
        algebraMap ℚ (CycField p)
          (Algebra.trace ℚ (CycField p) ((omega p ^ k : CycInt p) : CycField p)) := by
    rw [← htrInt, map_intCast]
  rw [hcast, trace_eq_sum_automorphisms, ← (cycGalEquiv p).symm.toEquiv.sum_comp]
  have hsumAut :
      ∑ u : (ZMod p)ˣ, (cycGalEquiv p).symm u ((omega p ^ k : CycInt p) : CycField p) =
        ∑ u : (ZMod p)ˣ, omegaField p ^ ((u : ZMod p) * (k : ZMod p)).val := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcoePow : ((omega p ^ k : CycInt p) : CycField p) = omegaField p ^ k := by
      simp [omega_coe]
    rw [hcoePow, map_pow, cycGalEquiv_symm_apply_omegaField, ← pow_mul,
      ← pow_zmod_natCast (omegaField_isPrimitiveRoot p).pow_eq_one]
    congr 2
    push_cast
    simp
  change (∑ u : (ZMod p)ˣ, (cycGalEquiv p).symm u ((omega p ^ k : CycInt p) : CycField p)) = _
  rw [hsumAut]
  -- Complete the sum over `(ZMod p)ˣ` to all of `ZMod p` by adding `a = 0` (which contributes `1`).
  have hcomplete :
      (1 : CycField p) + ∑ u : (ZMod p)ˣ, omegaField p ^ ((u : ZMod p) * (k : ZMod p)).val =
        ∑ a : ZMod p, omegaField p ^ (a * (k : ZMod p)).val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [zero_mul, ZMod.val_zero, pow_zero]
    congr 1
    symm
    refine Finset.sum_nbij'
      (fun a => if ha : a ≠ 0 then Units.mk0 a ha else 1)
      (fun u => (u : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u _; simp [u.ne_zero]
    · intro a ha
      rw [Finset.mem_erase] at ha
      simp [ha.1]
    · intro u _
      simp [u.ne_zero]
    · intro a ha
      rw [Finset.mem_erase] at ha
      simp [ha.1]
  have hsumAll := sum_pow_zmod_mul_eq (omegaField_isPrimitiveRoot p) (k : ZMod p)
  have heq :
      ∑ u : (ZMod p)ˣ, omegaField p ^ ((u : ZMod p) * (k : ZMod p)).val =
        (if (k : ZMod p) = 0 then (p : CycField p) else 0) - 1 := by
    have := eq_sub_of_add_eq' (hcomplete.trans hsumAll)
    exact this
  rw [heq]
  by_cases hdvd : p ∣ k
  · have hzero : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hdvd
    rw [ite_eq_left hzero, ite_eq_left hdvd]
    push_cast
    rfl
  · have hne : (k : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k p).1 hdvd
    rw [ite_eq_right hne, ite_eq_right hdvd]
    simp

theorem trace_piElem_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Algebra.trace ℤ (CycInt p) (piElem p ^ n) =
      (p : ℤ) * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => p ∣ k),
        (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) := by
  have hexpand : piElem p ^ n =
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : CycInt p) * omega p ^ k := by
    unfold piElem
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    push_cast
    ring
  rw [hexpand, map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      Algebra.trace ℤ (CycInt p) (((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : CycInt p) * omega p ^ k) =
        ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) * (if p ∣ k then (p : ℤ) else 0) -
          ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) := by
    intro k _
    have hsmul :
        (((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : CycInt p) * omega p ^ k) =
          ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) • (omega p ^ k) := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [hsmul, LinearMap.map_smul, smul_eq_mul, trace_omega_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have haltZero : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) = 0 := by
    have h := add_pow (-1 : ℤ) (1 : ℤ) n
    rw [neg_add_cancel, zero_pow (Nat.ne_of_gt hn)] at h
    simpa [one_pow, mul_one] using h.symm
  rw [haltZero, sub_zero, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem trace_piElem_pow_pred {p : ℕ} [Fact p.Prime] :
    Algebra.trace ℤ (CycInt p) (piElem p ^ (p - 1)) = (p : ℤ) := by
  have hpTwo : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [trace_piElem_pow (by omega : 1 ≤ p - 1)]
  have hfilt : (Finset.range (p - 1 + 1)).filter (fun k => p ∣ k) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hkLt, hdvd⟩
      by_contra hne
      have hpos : 0 < k := Nat.pos_of_ne_zero hne
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    · rintro rfl
      exact ⟨by omega, dvd_zero p⟩
  rw [hfilt]
  simp

theorem trace_piElem_pow_prime {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    Algebra.trace ℤ (CycInt p) (piElem p ^ p) = 0 := by
  rw [trace_piElem_pow (Fact.out : p.Prime).pos]
  have hfilt : (Finset.range (p + 1)).filter (fun k => p ∣ k) = {0, p} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hkLt, ⟨q, rfl⟩⟩
      have hqLe : q ≤ 1 := by
        by_contra hgt
        have : p * 2 ≤ p * q := Nat.mul_le_mul_left p (by omega)
        have := (Fact.out : p.Prime).two_le
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hqLe with hqZero | hqOne
      · rw [hqZero]; simp
      · rw [hqOne]; simp
    · rintro (hkEq | hkEq)
      · rw [hkEq]; exact ⟨Nat.succ_pos p, dvd_zero p⟩
      · rw [hkEq]; exact ⟨Nat.lt_succ_self p, dvd_refl p⟩
  rw [hfilt, Finset.sum_pair (Fact.out : p.Prime).ne_zero.symm]
  have hneg : (-1 : ℤ) ^ p = -1 := (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hodd).neg_one_pow
  simp [hneg]

theorem trace_piElem_pow_two_mul {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    Algebra.trace ℤ (CycInt p) (piElem p ^ (2 * p)) =
      -(p : ℤ) * ((Nat.choose (2 * p) p : ℤ) - 2) := by
  have hpPos : 0 < p := (Fact.out : p.Prime).pos
  rw [trace_piElem_pow (by omega : 1 ≤ 2 * p)]
  have hfilt : (Finset.range (2 * p + 1)).filter (fun k => p ∣ k) = {0, p, 2 * p} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hkLt, ⟨q, rfl⟩⟩
      have hqLe : q ≤ 2 := by
        by_contra hgt
        have : p * 3 ≤ p * q := Nat.mul_le_mul_left p (by omega)
        omega
      have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases this with hqZero | hqOne | hqTwo
      · left; rw [hqZero]; simp
      · right; left; rw [hqOne]; simp
      · right; right; rw [hqTwo]; ring
    · rintro (hkEq | hkEq | hkEq)
      · rw [hkEq]; exact ⟨by omega, dvd_zero p⟩
      · rw [hkEq]; exact ⟨by omega, dvd_refl p⟩
      · rw [hkEq]; exact ⟨by omega, dvd_mul_left p 2⟩
  rw [hfilt]
  have hzeroNe : (0 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by simp; omega
  have hpNe : p ≠ 2 * p := by omega
  rw [Finset.sum_insert hzeroNe, Finset.sum_pair hpNe]
  have hnegP : (-1 : ℤ) ^ p = -1 := (Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hodd).neg_one_pow
  have hposTwoP : (-1 : ℤ) ^ (2 * p) = 1 := (even_two_mul p).neg_one_pow
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hnegP, hposTwoP,
    Nat.choose_self]
  ring

theorem p_pow_four_dvd_trace_piElem_pow_two_mul {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p) :
    (p : ℤ) ^ 4 ∣ Algebra.trace ℤ (CycInt p) (piElem p ^ (2 * p)) := by
  have hodd : p ≠ 2 := by omega
  rw [trace_piElem_pow_two_mul hodd]
  rcases wolstenholme_choose_two_mul hpGe with ⟨quot, hquot⟩
  rw [hquot]
  refine ⟨-quot, by ring⟩

/-! ### `p`-power trace divisibility for multiples of `π^m` -/

theorem p_dvd_trace_piElem_mul {p : ℕ} [Fact p.Prime] (x : CycInt p) :
    (p : ℤ) ∣ Algebra.trace ℤ (CycInt p) (piElem p * x) := by
  rcases eq_sum_int_mul_omega_pow x with ⟨n, coeff, rfl⟩
  rw [Finset.mul_sum, map_sum]
  refine Finset.dvd_sum fun idx _ => ?_
  have hterm : piElem p * ((coeff idx : CycInt p) * omega p ^ idx.val) =
      coeff idx • (omega p ^ idx.val - omega p ^ (idx.val + 1)) := by
    rw [zsmul_eq_mul]
    unfold piElem
    rw [pow_succ]
    ring
  rw [hterm, LinearMap.map_smul, smul_eq_mul, map_sub, trace_omega_pow, trace_omega_pow]
  refine dvd_mul_of_dvd_right ?_ _
  split_ifs
  · exact ⟨0, by ring⟩
  · exact ⟨1, by ring⟩
  · exact ⟨-1, by ring⟩
  · exact ⟨0, by ring⟩

theorem p_pow_succ_dvd_trace_piElem_pow_mul {p : ℕ} [Fact p.Prime] (r : ℕ) (x : CycInt p) :
    (p : ℤ) ^ (r + 1) ∣ Algebra.trace ℤ (CycInt p) (piElem p ^ (r * (p - 1) + 1) * x) := by
  rcases p_dvd_piElem_pow_pred p with ⟨unit, hunit⟩
  have hpow : piElem p ^ (r * (p - 1) + 1) * x =
      ((p : ℤ) ^ r) • (piElem p * (unit ^ r * x)) := by
    rw [zsmul_eq_mul, pow_succ, mul_comm r (p - 1), pow_mul, hunit, mul_pow]
    push_cast
    ring
  rw [hpow, LinearMap.map_smul, smul_eq_mul, pow_succ]
  exact mul_dvd_mul_left ((p : ℤ) ^ r) (p_dvd_trace_piElem_mul _)

theorem p_pow_succ_dvd_trace_piElem_pow_mul_of_le {p : ℕ} [Fact p.Prime] {r m : ℕ}
    (hm : r * (p - 1) + 1 ≤ m) (x : CycInt p) :
    (p : ℤ) ^ (r + 1) ∣ Algebra.trace ℤ (CycInt p) (piElem p ^ m * x) := by
  have hsplit : m = (r * (p - 1) + 1) + (m - (r * (p - 1) + 1)) := (Nat.add_sub_of_le hm).symm
  rw [hsplit, pow_add (piElem p), mul_assoc]
  exact p_pow_succ_dvd_trace_piElem_pow_mul r _

/-- **Wolstenholme `p^4` trace divisibility**: for every prime `p ≥ 5` and every `γ : CycInt p`,
`p^4 ∣ Tr((π^2 * γ)^p)`. -/
theorem p_pow_four_dvd_trace_piElem_sq_mul_pow {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p)
    (γ : CycInt p) :
    (p : ℤ) ^ 4 ∣ Algebra.trace ℤ (CycInt p) ((piElem p ^ 2 * γ) ^ p) := by
  rcases exists_int_sub_piElem_dvd γ with ⟨a, β, hβ⟩
  have hγ : γ = piElem p * β + (a : CycInt p) := by
    calc
      γ = (γ - (a : CycInt p)) + (a : CycInt p) := by ring
      _ = piElem p * β + (a : CycInt p) := by rw [hβ]
  rw [hγ, mul_pow, ← pow_mul, add_pow, Finset.mul_sum, map_sum]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  by_cases hkZero : k = 0
  · subst hkZero
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero, one_mul]
    have hsmul : piElem p ^ (2 * p) * (a : CycInt p) ^ p = (a ^ p) • (piElem p ^ (2 * p)) := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [hsmul, LinearMap.map_smul, smul_eq_mul]
    exact dvd_mul_of_dvd_right (p_pow_four_dvd_trace_piElem_pow_two_mul hpGe) _
  · by_cases hkP : k = p
    · rw [hkP]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      rw [mul_pow]
      have hrew : piElem p ^ (2 * p) * (piElem p ^ p * β ^ p) = piElem p ^ (3 * p) * β ^ p := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      rw [hrew]
      exact p_pow_succ_dvd_trace_piElem_pow_mul_of_le (r := 3) (m := 3 * p) (by omega) (β ^ p)
    · have hkPos : 0 < k := Nat.pos_of_ne_zero hkZero
      have hkLt : k < p := by omega
      have hchoose : p ∣ Nat.choose p k :=
        Nat.Prime.dvd_choose_self (Fact.out : p.Prime) hkZero hkLt
      rcases hchoose with ⟨q, hq⟩
      have hterm :
          piElem p ^ (2 * p) * ((piElem p * β) ^ k * (a : CycInt p) ^ (p - k) * (Nat.choose p k : CycInt p)) =
            (p : ℤ) • (piElem p ^ (2 * p + k) * ((a : CycInt p) ^ (p - k) * β ^ k * (q : CycInt p))) := by
        rw [zsmul_eq_mul, hq, mul_pow, pow_add]
        push_cast
        ring
      rw [hterm, LinearMap.map_smul, smul_eq_mul]
      have hcube : (p : ℤ) ^ 3 ∣
          Algebra.trace ℤ (CycInt p)
            (piElem p ^ (2 * p + k) * ((a : CycInt p) ^ (p - k) * β ^ k * (q : CycInt p))) :=
        p_pow_succ_dvd_trace_piElem_pow_mul_of_le (r := 2) (m := 2 * p + k) (by omega) _
      have hpowFour : (p : ℤ) ^ 4 = (p : ℤ) * (p : ℤ) ^ 3 := by ring
      rw [hpowFour]
      exact mul_dvd_mul_left (p : ℤ) hcube

/-! ### Kronecker exact trace vanishing for global units in `CycInt p` -/

/-- For every odd prime `p`, `CycField p` is a CM field. -/
theorem isCMField_cycField {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    NumberField.IsCMField (CycField p) := by
  have hgtTwo : 2 < p := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact IsCyclotomicExtension.Rat.isCMField (CycField p) (S := {p}) ⟨p, Set.mem_singleton p, hgtTwo⟩

/-- Complex conjugation on `CycInt p` sends `omega p` to `omega p ^ (p - 1)`. -/
theorem ringOfIntegersComplexConj_omega {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    have : NumberField.IsCMField (CycField p) := isCMField_cycField hodd
    NumberField.IsCMField.ringOfIntegersComplexConj (CycField p) (omega p) = omega p ^ (p - 1) := by
  let : NumberField.IsCMField (CycField p) := isCMField_cycField hodd
  apply Subtype.coe_injective
  change (NumberField.IsCMField.ringOfIntegersComplexConj (CycField p) (omega p) : CycField p) =
    ((omega p ^ (p - 1) : CycInt p) : CycField p)
  have hcoePow : ((omega p ^ (p - 1) : CycInt p) : CycField p) = omegaField p ^ (p - 1) := by
    simp [omega_coe]
  rw [NumberField.IsCMField.coe_ringOfIntegersComplexConj, omega_coe, hcoePow]
  let φ : CycField p →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := CycField p)).toRingHom
  apply φ.injective
  rw [NumberField.IsCMField.complexEmbedding_complexConj, map_pow]
  have hprimC : IsPrimitiveRoot (φ (omegaField p)) p :=
    (omegaField_isPrimitiveRoot p).map_of_injective φ.injective
  have hnormOne : ‖φ (omegaField p)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hprimC.pow_eq_one (Fact.out : p.Prime).ne_zero
  have hmulStar : star (φ (omegaField p)) * φ (omegaField p) = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnormOne]
    norm_num
  have hmulPow : φ (omegaField p) ^ (p - 1) * φ (omegaField p) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, hprimC.pow_eq_one]
  have hne : φ (omegaField p) ≠ 0 := hprimC.ne_zero (Fact.out : p.Prime).ne_zero
  exact mul_right_cancel₀ hne (hmulStar.trans hmulPow.symm)

/-- Complex conjugation fixes every element of `CycInt p` modulo `π`. -/
theorem piElem_dvd_ringOfIntegersComplexConj_sub {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (x : CycInt p) :
    have : NumberField.IsCMField (CycField p) := isCMField_cycField hodd
    piElem p ∣ NumberField.IsCMField.ringOfIntegersComplexConj (CycField p) x - x := by
  let : NumberField.IsCMField (CycField p) := isCMField_cycField hodd
  dsimp only
  rcases eq_sum_int_mul_omega_pow x with ⟨n, coeff, rfl⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun idx _ => ?_
  rw [map_mul, map_intCast, map_pow, ringOfIntegersComplexConj_omega hodd, ← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  have hsub : (omega p ^ (p - 1)) ^ idx.val - omega p ^ idx.val =
      (omega p ^ ((p - 1) * idx.val) - 1) - (omega p ^ idx.val - 1) := by
    rw [← pow_mul]; ring
  rw [hsub]
  exact dvd_sub (piElem_dvd_omega_pow_sub_one p _) (piElem_dvd_omega_pow_sub_one p _)

/-- **Kronecker unit trace vanishing**: for every odd prime `p` and every global unit
`ε : CycInt p`, `Tr((π * ε)^p) = 0` identically in `ℤ`. -/
theorem trace_piElem_mul_unit_pow_eq_zero {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    {ε : CycInt p} (hunit : IsUnit ε) :
    Algebra.trace ℤ (CycInt p) ((piElem p * ε) ^ p) = 0 := by
  let : NumberField.IsCMField (CycField p) := isCMField_cycField hodd
  let conj := NumberField.IsCMField.ringOfIntegersComplexConj (CycField p)
  rcases hunit with ⟨u, rfl⟩
  -- By Kronecker (`unitsMulComplexConjInv`), `u * (conj u)⁻¹` is torsion in `CycField p`.
  let quotTor := NumberField.IsCMField.unitsMulComplexConjInv (CycField p) u
  have hfinOrd : IsOfFinOrder (((quotTor : (CycInt p)ˣ) : CycInt p) : CycField p) := by
    have htorUnit : IsOfFinOrder (quotTor : (CycInt p)ˣ) := quotTor.2
    rcases isOfFinOrder_iff_pow_eq_one.1 htorUnit with ⟨ord, hordPos, hordEq⟩
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨ord, hordPos, ?_⟩
    have hcoe : ((((quotTor : (CycInt p)ˣ) ^ ord : (CycInt p)ˣ) : CycInt p) : CycField p) = 1 := by
      rw [hordEq]; simp
    simpa using hcoe
  have hpOdd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) hodd
  obtain ⟨s, _, hs⟩ :=
    (omegaField_isPrimitiveRoot p).exists_pow_or_neg_mul_pow_of_isOfFinOrder hpOdd hfinOrd
  -- Lift `quotTor = ± ω^s` back to `CycInt p` as `(u : CycInt p) = ± ω^s * conj u`.
  have hquotEq :
      ((quotTor : (CycInt p)ˣ) : CycInt p) * conj (u : CycInt p) = (u : CycInt p) := by
    have happly : (quotTor : (CycInt p)ˣ) =
        u * (NumberField.IsCMField.unitsComplexConj (CycField p) u)⁻¹ := rfl
    have hmul : (quotTor : (CycInt p)ˣ) * NumberField.IsCMField.unitsComplexConj (CycField p) u = u := by
      rw [happly, inv_mul_cancel_right]
    exact congrArg Units.val hmul
  have hrel : (u : CycInt p) = omega p ^ s * conj (u : CycInt p) ∨
      (u : CycInt p) = -(omega p ^ s * conj (u : CycInt p)) := by
    rcases hs with hpos | hneg
    · left
      have hq : ((quotTor : (CycInt p)ˣ) : CycInt p) = omega p ^ s := by
        apply Subtype.coe_injective
        change (((quotTor : (CycInt p)ˣ) : CycInt p) : CycField p) = ((omega p ^ s : CycInt p) : CycField p)
        simpa [omega_coe] using hpos
      conv_lhs => rw [← hquotEq]
      rw [hq]
    · right
      have hq : ((quotTor : (CycInt p)ˣ) : CycInt p) = -(omega p ^ s) := by
        apply Subtype.coe_injective
        change (((quotTor : (CycInt p)ˣ) : CycInt p) : CycField p) = ((-(omega p ^ s) : CycInt p) : CycField p)
        simpa [omega_coe] using hneg
      conv_lhs => rw [← hquotEq]
      rw [hq, neg_mul]
  -- Rule out the negative sign modulo `π` since `p` is odd and `u` is a unit.
  have hposSign : (u : CycInt p) = omega p ^ s * conj (u : CycInt p) := by
    rcases hrel with hpos | hneg
    · exact hpos
    · exfalso
      have htwoU : piElem p ∣ (2 : CycInt p) * (u : CycInt p) := by
        have hdecomp : (2 : CycInt p) * (u : CycInt p) =
            ((u : CycInt p) - conj (u : CycInt p)) - (omega p ^ s - 1) * conj (u : CycInt p) := by
          have hadd : (u : CycInt p) + omega p ^ s * conj (u : CycInt p) = 0 :=
            add_eq_zero_iff_eq_neg.2 hneg
          linear_combination hadd
        rw [hdecomp]
        have hconjDvd : piElem p ∣ (u : CycInt p) - conj (u : CycInt p) := by
          have h := piElem_dvd_ringOfIntegersComplexConj_sub hodd (u : CycInt p)
          simpa [conj] using h.neg_right
        exact dvd_sub hconjDvd (dvd_mul_of_dvd_left (piElem_dvd_omega_pow_sub_one p s) _)
      have htwoDvd : piElem p ∣ (2 : CycInt p) := by
        have h := mul_dvd_mul_right htwoU (↑u⁻¹ : CycInt p)
        simpa [mul_assoc] using h
      have hpDvdTwo : (p : ℤ) ∣ 2 := piElem_dvd_intCast_iff.1 (by simpa using htwoDvd)
      have hle : p ≤ 2 := by
        have hnat : p ∣ 2 := Int.ofNat_dvd.1 hpDvdTwo
        exact Nat.le_of_dvd (by decide) hnat
      have := (Fact.out : p.Prime).two_le
      omega
  -- Compute `conj ((π * u)^p) = -(π * u)^p`!
  have hconjPi : conj (piElem p) = -(omega p ^ (p - 1) * piElem p) := by
    unfold piElem
    rw [map_sub, map_one, ringOfIntegersComplexConj_omega hodd]
    have hpow : omega p ^ (p - 1) * omega p = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, omega_pow_prime]
    calc
      1 - omega p ^ (p - 1) = omega p ^ (p - 1) * omega p - omega p ^ (p - 1) := by rw [hpow]
      _ = -(omega p ^ (p - 1) * (1 - omega p)) := by ring
  have hconjU : conj (u : CycInt p) = (omega p ^ (p - 1)) ^ s * (u : CycInt p) := by
    have hmul : (omega p ^ (p - 1)) ^ s * omega p ^ s = 1 := by
      rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, omega_pow_prime, one_pow]
    calc
      conj (u : CycInt p) = 1 * conj (u : CycInt p) := (one_mul _).symm
      _ = ((omega p ^ (p - 1)) ^ s * omega p ^ s) * conj (u : CycInt p) := by rw [hmul]
      _ = (omega p ^ (p - 1)) ^ s * (omega p ^ s * conj (u : CycInt p)) := by rw [mul_assoc]
      _ = (omega p ^ (p - 1)) ^ s * (u : CycInt p) := by rw [← hposSign]
  have hconjPow : conj ((piElem p * (u : CycInt p)) ^ p) = -((piElem p * (u : CycInt p)) ^ p) := by
    rw [map_pow, map_mul, hconjPi, hconjU]
    have hnegOne : (-1 : CycInt p) ^ p = -1 := hpOdd.neg_one_pow
    have hrootP : (omega p ^ (p - 1) * (omega p ^ (p - 1)) ^ s) ^ p = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm (p - 1) p, pow_mul, omega_pow_prime, one_pow, one_mul,
        ← pow_mul, ← pow_mul]
      have hmul : (p - 1) * (s * p) = p * ((p - 1) * s) := by ring
      rw [hmul, pow_mul, omega_pow_prime, one_pow]
    calc
      (-(omega p ^ (p - 1) * piElem p) * ((omega p ^ (p - 1)) ^ s * (u : CycInt p))) ^ p
          = ((-1 : CycInt p) * (omega p ^ (p - 1) * (omega p ^ (p - 1)) ^ s) *
              (piElem p * (u : CycInt p))) ^ p := by ring
      _ = (-1 : CycInt p) ^ p * (omega p ^ (p - 1) * (omega p ^ (p - 1)) ^ s) ^ p *
            (piElem p * (u : CycInt p)) ^ p := by rw [mul_pow, mul_pow]
      _ = -((piElem p * (u : CycInt p)) ^ p) := by rw [hnegOne, hrootP]; ring
  -- Since `conj` is a `ℤ`-algebra automorphism of `CycInt p`, it preserves `Algebra.trace ℤ (CycInt p)`.
  have htrConj :
      Algebra.trace ℤ (CycInt p) (conj ((piElem p * (u : CycInt p)) ^ p)) =
        Algebra.trace ℤ (CycInt p) ((piElem p * (u : CycInt p)) ^ p) := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_trace_int, Algebra.coe_trace_int, NumberField.IsCMField.coe_ringOfIntegersComplexConj]
    exact Algebra.trace_eq_of_algEquiv
      ((NumberField.IsCMField.complexConj (CycField p)).restrictScalars ℚ) _
  rw [hconjPow, map_neg] at htrConj
  linarith

/-! ### Boundary unit-shift contradiction for primes `p ≥ 5` -/

/-- If `p ≥ 5` is prime, `η` and `ηInf` are global units in `CycInt p`, `r : ℤ`, and
`π^p ∣ π * η - (π * ηInf - p * r)`, then `p ∣ r`. -/
theorem p_dvd_of_piElem_pow_prime_dvd_unit_shift {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p)
    {η ηInf : CycInt p} (hη : IsUnit η) (hηInf : IsUnit ηInf) {r : ℤ}
    (hdvd : piElem p ^ p ∣ piElem p * η - (piElem p * ηInf - ((p * r : ℤ) : CycInt p))) :
    (p : ℤ) ∣ r := by
  have hodd : p ≠ 2 := by omega
  rcases hdvd with ⟨δ, hδ⟩
  have heq : piElem p * η = (piElem p * ηInf - ((p * r : ℤ) : CycInt p)) + piElem p ^ p * δ := by
    calc
      piElem p * η
          = (piElem p * ηInf - ((p * r : ℤ) : CycInt p)) +
              (piElem p * η - (piElem p * ηInf - ((p * r : ℤ) : CycInt p))) := by ring
      _ = (piElem p * ηInf - ((p * r : ℤ) : CycInt p)) + piElem p ^ p * δ := by rw [hδ]
  -- Step 1: Dropping `π^p * δ` changes `Tr((·)^p)` by a multiple of `p^4`.
  set base : CycInt p := piElem p * ηInf - ((p * r : ℤ) : CycInt p) with hbase
  have hpiDvdBase : piElem p ∣ base := by
    refine dvd_sub (dvd_mul_right _ _) ?_
    rw [Int.cast_mul, Int.cast_natCast]
    exact dvd_mul_of_dvd_left (piElem_dvd_p p) _
  rcases hpiDvdBase with ⟨baseQ, hbaseQ⟩
  have hdrop :
      (p : ℤ) ^ 4 ∣
        Algebra.trace ℤ (CycInt p) ((base + piElem p ^ p * δ) ^ p) -
          Algebra.trace ℤ (CycInt p) (base ^ p) := by
    rw [add_comm base (piElem p ^ p * δ), add_pow, Finset.sum_range_succ', pow_zero, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, map_add, add_sub_cancel_right, map_sum]
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases hkTop : k + 1 = p
    · rw [hkTop, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
        mul_pow, ← pow_mul]
      have hbound : 3 * (p - 1) + 1 ≤ p * p := by
        have hsq : 5 * p ≤ p * p := Nat.mul_le_mul_right p hpGe
        omega
      exact p_pow_succ_dvd_trace_piElem_pow_mul_of_le (r := 3) (m := p * p) hbound (δ ^ p)
    · have hkPos : 1 ≤ k + 1 := Nat.succ_pos k
      have hkLt : k + 1 < p := by omega
      have hchoose : p ∣ Nat.choose p (k + 1) :=
        Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (Nat.succ_ne_zero k) hkLt
      rcases hchoose with ⟨q, hq⟩
      have hterm :
          (piElem p ^ p * δ) ^ (k + 1) * base ^ (p - (k + 1)) * (Nat.choose p (k + 1) : CycInt p) =
            (p : ℤ) • (piElem p ^ ((p - (k + 1)) + p * (k + 1)) *
              (baseQ ^ (p - (k + 1)) * δ ^ (k + 1) * (q : CycInt p))) := by
        rw [hbaseQ, mul_pow, mul_pow, ← pow_mul, hq, zsmul_eq_mul, pow_add]
        push_cast
        ring
      rw [hterm, LinearMap.map_smul, smul_eq_mul]
      have hexp : 2 * (p - 1) + 1 ≤ (p - (k + 1)) + p * (k + 1) := by
        cases k with
        | zero => omega
        | succ m =>
            have hmul : p * 2 ≤ p * (m + 1 + 1) := Nat.mul_le_mul_left p (by omega)
            omega
      have hcube : (p : ℤ) ^ 3 ∣
          Algebra.trace ℤ (CycInt p)
            (piElem p ^ ((p - (k + 1)) + p * (k + 1)) *
              (baseQ ^ (p - (k + 1)) * δ ^ (k + 1) * (q : CycInt p))) :=
        p_pow_succ_dvd_trace_piElem_pow_mul_of_le (r := 2) (m := (p - (k + 1)) + p * (k + 1)) hexp _
      have hpowFour : (p : ℤ) ^ 4 = (p : ℤ) * (p : ℤ) ^ 3 := by ring
      rw [hpowFour]
      exact mul_dvd_mul_left (p : ℤ) hcube
  -- Step 2: Expand `Tr(base^p)` modulo `p^4`: only `k = 1` survives!
  have hexpandBase :
      (p : ℤ) ^ 4 ∣
        Algebra.trace ℤ (CycInt p) (base ^ p) -
          (-(p : ℤ) ^ 2 * r * Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1))) := by
    have hsubEq : base = (-((p * r : ℤ) : CycInt p)) + piElem p * ηInf := by
      rw [hbase]; ring
    rw [hsubEq, add_pow, map_sum]
    have hzeroMem : 0 ∈ Finset.range (p + 1) := Finset.mem_range.2 (Nat.succ_pos p)
    have honeMem : 1 ∈ (Finset.range (p + 1)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]
      exact ⟨by decide, by omega⟩
    rw [← Finset.add_sum_erase _ _ hzeroMem, ← Finset.add_sum_erase _ _ honeMem]
    have htermZero :
        Algebra.trace ℤ (CycInt p)
          ((-((p * r : ℤ) : CycInt p)) ^ 0 * (piElem p * ηInf) ^ (p - 0) *
            (Nat.choose p 0 : CycInt p)) = 0 := by
      simp only [Nat.sub_zero, pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one]
      exact trace_piElem_mul_unit_pow_eq_zero hodd hηInf
    have htermOne :
        Algebra.trace ℤ (CycInt p)
          ((-((p * r : ℤ) : CycInt p)) ^ 1 * (piElem p * ηInf) ^ (p - 1) *
            (Nat.choose p 1 : CycInt p)) =
        -(p : ℤ) ^ 2 * r * Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1)) := by
      have hsmul :
          (-((p * r : ℤ) : CycInt p)) ^ 1 * (piElem p * ηInf) ^ (p - 1) * (Nat.choose p 1 : CycInt p) =
            (-(p : ℤ) ^ 2 * r) • ((piElem p * ηInf) ^ (p - 1)) := by
        rw [pow_one, Nat.choose_one_right, zsmul_eq_mul]
        push_cast
        ring
      rw [hsmul, LinearMap.map_smul, smul_eq_mul]
    rw [htermZero, zero_add, htermOne, add_sub_cancel_left]
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hk
    have hkGeTwo : 2 ≤ k := by omega
    by_cases hkP : k = p
    · rw [hkP]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      have hsmul : (-((p * r : ℤ) : CycInt p)) ^ p = ((-(p : ℤ) * r) ^ p) • (1 : CycInt p) := by
        rw [zsmul_eq_mul, mul_one]; push_cast; ring
      rw [hsmul, LinearMap.map_smul, smul_eq_mul]
      have hdvdP : (p : ℤ) ^ 4 ∣ (-(p : ℤ) * r) ^ p := by
        have hsplit : (-(p : ℤ) * r) ^ p = (p : ℤ) ^ p * ((-r) ^ p) := by
          rw [← mul_pow]; congr 1; ring
        rw [hsplit]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : 4 ≤ p)) _
      exact dvd_mul_of_dvd_left hdvdP _
    · have hkLt : k < p := by omega
      have hchoose : p ∣ Nat.choose p k :=
        Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (by omega) hkLt
      rcases hchoose with ⟨q, hq⟩
      have hterm :
          (-((p * r : ℤ) : CycInt p)) ^ k * (piElem p * ηInf) ^ (p - k) * (Nat.choose p k : CycInt p) =
            ((p : ℤ) ^ 3) •
              (piElem p * (piElem p ^ (p - k - 1) * ηInf ^ (p - k) *
                ((p : CycInt p) ^ (k - 2) * (-((r : CycInt p))) ^ k * (q : CycInt p)))) := by
        have hpk : p - k = (p - k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p - k)).symm
        have hkSplit : k = 2 + (k - 2) := (Nat.add_sub_of_le hkGeTwo).symm
        rw [zsmul_eq_mul, mul_pow, hq]
        have hpiSplit : piElem p ^ (p - k) = piElem p * piElem p ^ (p - k - 1) := by
          conv_lhs => rw [hpk, pow_succ, mul_comm]
        have hnegSplit : (-((p * r : ℤ) : CycInt p)) ^ k =
            (p : CycInt p) ^ 2 * (p : CycInt p) ^ (k - 2) * (-((r : CycInt p))) ^ k := by
          have hneg : -((p * r : ℤ) : CycInt p) = (p : CycInt p) * (-((r : CycInt p))) := by
            push_cast; ring
          rw [hneg, mul_pow, ← pow_add, ← hkSplit]
        rw [hpiSplit, hnegSplit]
        push_cast
        ring
      rw [hterm, LinearMap.map_smul, smul_eq_mul]
      have hpowFour : (p : ℤ) ^ 4 = (p : ℤ) ^ 3 * (p : ℤ) := by ring
      rw [hpowFour]
      exact mul_dvd_mul_left ((p : ℤ) ^ 3) (p_dvd_trace_piElem_mul _)
  -- Step 3: `Tr((π * ηInf)^(p-1)) ≡ p [MOD p^2]` by Fermat's Little Theorem!
  have htrPred :
      (p : ℤ) ^ 2 ∣ Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1)) - (p : ℤ) := by
    rcases exists_int_sub_piElem_dvd ηInf with ⟨a, β, hβ⟩
    have haNotDvd : ¬ (p : ℤ) ∣ a := by
      intro hdvdA
      have hpiA : piElem p ∣ (a : CycInt p) := piElem_dvd_intCast_iff.2 hdvdA
      have hpiSub : piElem p ∣ ηInf - (a : CycInt p) := ⟨β, hβ⟩
      have hpiEta : piElem p ∣ ηInf := by
        have := dvd_add hpiSub hpiA
        simpa using this
      exact piElem_not_isUnit p (isUnit_of_dvd_unit hpiEta hηInf)
    have hfermat : (p : ℤ) ∣ a ^ (p - 1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have haNe : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 haNotDvd
      rw [ZMod.pow_card_sub_one_eq_one haNe, sub_self]
    have hpiFermat : piElem p ∣ ((a : CycInt p) ^ (p - 1) - 1) := by
      have hcast : ((a : CycInt p) ^ (p - 1) - 1) = ((a ^ (p - 1) - 1 : ℤ) : CycInt p) := by
        push_cast; rfl
      rw [hcast]
      exact piElem_dvd_intCast_iff.2 hfermat
    have hpiPowSub : piElem p ∣ ηInf ^ (p - 1) - (a : CycInt p) ^ (p - 1) :=
      dvd_trans ⟨β, hβ⟩ (sub_dvd_pow_sub_pow ηInf (a : CycInt p) (p - 1))
    have hpiOne : piElem p ∣ ηInf ^ (p - 1) - 1 := by
      have h := dvd_add hpiPowSub hpiFermat
      simpa using h
    rcases hpiOne with ⟨γ, hγ⟩
    have hrew :
        (piElem p * ηInf) ^ (p - 1) - piElem p ^ (p - 1) = piElem p ^ p * γ := by
      rw [mul_pow, ← mul_sub_one, hγ, ← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    have htrDiff :
        Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1)) - (p : ℤ) =
          Algebra.trace ℤ (CycInt p) (piElem p ^ p * γ) := by
      rw [← trace_piElem_pow_pred (p := p), ← map_sub, hrew]
    rw [htrDiff]
    exact p_pow_succ_dvd_trace_piElem_pow_mul_of_le (r := 1) (m := p) (by omega) γ
  -- Step 4: Combine Steps 1-3 with `Tr((π * η)^p) = 0` to deduce `p^4 ∣ r * p^3`, hence `p ∣ r`!
  have htrEta : Algebra.trace ℤ (CycInt p) ((base + piElem p ^ p * δ) ^ p) = 0 := by
    rw [← heq]
    exact trace_piElem_mul_unit_pow_eq_zero hodd hη
  rw [htrEta, zero_sub, dvd_neg] at hdrop
  have hmain :
      (p : ℤ) ^ 4 ∣ -(p : ℤ) ^ 2 * r * Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1)) := by
    have h := dvd_sub hdrop hexpandBase
    simpa using h
  have hdiff :
      (p : ℤ) ^ 4 ∣
        -(p : ℤ) ^ 2 * r * (Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1)) - (p : ℤ)) := by
    rcases htrPred with ⟨q, hq⟩
    rw [hq]
    refine ⟨-r * q, by ring⟩
  have hcube : (p : ℤ) ^ 4 ∣ -(p : ℤ) ^ 2 * r * (p : ℤ) := by
    have h := dvd_sub hmain hdiff
    have hsimp :
        -(p : ℤ) ^ 2 * r * Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1)) -
          -(p : ℤ) ^ 2 * r * (Algebra.trace ℤ (CycInt p) ((piElem p * ηInf) ^ (p - 1)) - (p : ℤ)) =
        -(p : ℤ) ^ 2 * r * (p : ℤ) := by ring
    rwa [hsimp] at h
  rcases hcube with ⟨q, hq⟩
  have hpCubeNe : (p : ℤ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨-q, ?_⟩
  apply mul_left_cancel₀ hpCubeNe
  linarith

end MetacyclicGroupDeterminants
