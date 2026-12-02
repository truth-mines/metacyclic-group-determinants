module

public import MetacyclicGroupDeterminants.ChallengeDefs
public import MetacyclicGroupDeterminants.WolstenholmeGaloisLog

/-!
# Main Theorems: Uniform-`p` Exclusion of `± p^(2*p + 3)` and the Divisibility Threshold

This module combines:
* `frobenius_factorization` and `p_sq_mul_thetaVal_eq` (`FrobeniusFactorization.lean`),
* `piElem_pow_prime_dvd_deltaVal_sub` (`NewtonTraceCongruence.lean`), and
* `p_pow_four_dvd_trace_piElem_sq_mul_pow`, `trace_piElem_mul_unit_pow_eq_zero`, and
  `p_dvd_of_piElem_pow_prime_dvd_unit_shift` (`WolstenholmeGaloisLog.lean`)

to prove:
1. `dvd_pow_two_mul_add_three_of_dvd_groupDet` (Panraksa Theorem A(c)): for every odd prime `p`
   and every `F : MetacyclicGroup p → ℤ`, `p ∣ groupDet F → p^(2*p + 3) ∣ groupDet F`.
2. `not_isGroupDeterminant_pow_two_mul_add_three` and
   `not_isGroupDeterminant_neg_pow_two_mul_add_three` (uniform-`p` resolution of Panraksa
   `arXiv:2611.38870` Section 8 open question): for every prime `p ≥ 5`, neither
   `(p : ℤ)^(2*p + 3)` nor `-((p : ℤ)^(2*p + 3))` is an integer group determinant of
   `C_{p^2} ⋊ C_p`.
-/

set_option autoImplicit false

@[expose] public section

namespace MetacyclicGroupDeterminants

open scoped BigOperators NumberField

/-! ### Divisibility properties of character values, `deltaVal`, and norms -/

theorem piElem_dvd_charLineVal_sub_aug {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ)
    (line : LineP p) :
    piElem p ∣ charLineVal F line - (aug F : CycInt p) := by
  unfold charLineVal charVal
  rw [aug_eq_sum_abelianSum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  have hfact :
      (abelianSum F i j : CycInt p) * omega p ^ (line.vec.1 * i + line.vec.2 * j).val -
          (abelianSum F i j : CycInt p) =
        (abelianSum F i j : CycInt p) * (omega p ^ (line.vec.1 * i + line.vec.2 * j).val - 1) := by
    ring
  rw [hfact]
  exact dvd_mul_of_dvd_right (piElem_dvd_omega_pow_sub_one p _) _

theorem p_dvd_thetaVal_sub_aug {p : ℕ} [Fact p.Prime] (F : MetacyclicGroup p → ℤ) :
    (p : ℤ) ∣ thetaVal F - aug F := by
  let term : (ZMod p → ZMod p × ZMod p) → ℤ := fun seq =>
    if (∑ idx : ZMod p, (seq idx).1 = 0 ∧ ∑ idx : ZMod p, (seq idx).2 = 0) then
      ∏ idx : ZMod p, abelianSum F (seq idx).1 (seq idx).2
    else 0
  have hsplit :
      thetaVal F =
        (∑ seq : ZMod p → ZMod p × ZMod p, if (∃ u v : ZMod p, seq u ≠ seq v) then term seq else 0) +
        (∑ seq : ZMod p → ZMod p × ZMod p, if ¬ (∃ u v : ZMod p, seq u ≠ seq v) then term seq else 0) := by
    unfold thetaVal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun seq _ => ?_
    by_cases hnc : ∃ u v : ZMod p, seq u ≠ seq v <;> simp [hnc, term]
  have hncDvd :
      (p : ℤ) ∣
        ∑ seq : ZMod p → ZMod p × ZMod p,
          if (∃ u v : ZMod p, seq u ≠ seq v) then term seq else 0 := by
    refine sum_nonconst_cyclic_dvd term fun seq shift => ?_
    dsimp only [term]
    have hfst : (∑ idx : ZMod p, (seq (idx + shift)).1) = ∑ idx : ZMod p, (seq idx).1 :=
      Equiv.sum_comp (Equiv.addRight shift) (fun idx => (seq idx).1)
    have hsnd : (∑ idx : ZMod p, (seq (idx + shift)).2) = ∑ idx : ZMod p, (seq idx).2 :=
      Equiv.sum_comp (Equiv.addRight shift) (fun idx => (seq idx).2)
    have hprod :
        (∏ idx : ZMod p, abelianSum F (seq (idx + shift)).1 (seq (idx + shift)).2) =
          ∏ idx : ZMod p, abelianSum F (seq idx).1 (seq idx).2 :=
      Equiv.prod_comp (Equiv.addRight shift) (fun idx => abelianSum F (seq idx).1 (seq idx).2)
    rw [hfst, hsnd, hprod]
  have hconstEq :
      (∑ seq : ZMod p → ZMod p × ZMod p,
        if ¬ (∃ u v : ZMod p, seq u ≠ seq v) then term seq else 0) =
      ∑ pair : ZMod p × ZMod p, abelianSum F pair.1 pair.2 ^ p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun seq => seq 0) (fun pair _ => pair) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro pair _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨u, v, huv⟩
      exact huv rfl
    · intro seq hseq
      rw [Finset.mem_filter] at hseq
      have hnc := hseq.2
      push Not at hnc
      funext idx
      exact (hnc idx 0).symm
    · intro _ _; rfl
    · intro seq hseq
      rw [Finset.mem_filter] at hseq
      have hnc := hseq.2
      push Not at hnc
      have hseqEq : seq = fun _ => seq 0 := by funext idx; exact hnc idx 0
      rw [hseqEq]
      dsimp only [term]
      have hsumZero : ∀ x : ZMod p, ∑ _idx : ZMod p, x = 0 := fun x => by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [hsumZero, hsumZero, ite_eq_left ⟨rfl, rfl⟩, Finset.prod_const, Finset.card_univ, ZMod.card]
  have hconstDvd :
      (p : ℤ) ∣ (∑ pair : ZMod p × ZMod p, abelianSum F pair.1 pair.2 ^ p) - aug F := by
    rw [aug_eq_sum_abelianSum, ← Fintype.sum_prod_type', ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun pair _ => ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  rw [hsplit, hconstEq, add_sub_assoc]
  exact dvd_add hncDvd hconstDvd

theorem piElem_dvd_deltaVal_sub_aug {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (F : MetacyclicGroup p → ℤ) :
    piElem p ∣ deltaVal F - (aug F : CycInt p) := by
  have hmain :
      piElem p ∣
        deltaVal F - (charLineVal F LineP.inf + (thetaVal F : CycInt p) - (aug F : CycInt p)) :=
    (dvd_pow_self (piElem p) (Fact.out : p.Prime).ne_zero).trans
      (piElem_pow_prime_dvd_deltaVal_sub hodd F)
  have hinf : piElem p ∣ charLineVal F LineP.inf - (aug F : CycInt p) :=
    piElem_dvd_charLineVal_sub_aug F LineP.inf
  have htheta : piElem p ∣ (thetaVal F : CycInt p) - (aug F : CycInt p) := by
    rw [← Int.cast_sub]
    exact piElem_dvd_intCast_iff.2 (p_dvd_thetaVal_sub_aug F)
  have hsum :
      deltaVal F - (aug F : CycInt p) =
        (deltaVal F - (charLineVal F LineP.inf + (thetaVal F : CycInt p) - (aug F : CycInt p))) +
        (charLineVal F LineP.inf - (aug F : CycInt p)) +
        ((thetaVal F : CycInt p) - (aug F : CycInt p)) := by ring
  rw [hsum]
  exact dvd_add (dvd_add hmain hinf) htheta

/-- Express `((Algebra.norm ℤ x : ℤ) : CycInt p)` as the product of Galois conjugates of `x`. -/
private theorem intCast_norm_eq_prod_gal {p : ℕ} [Fact p.Prime] (x : CycInt p) :
    ((Algebra.norm ℤ x : ℤ) : CycInt p) =
      ∏ u : (ZMod p)ˣ,
        NumberField.RingOfIntegers.mapRingEquiv ((cycGalEquiv p).symm u).toRingEquiv x := by
  apply Subtype.coe_injective
  change algebraMap (CycInt p) (CycField p) ((Algebra.norm ℤ x : ℤ) : CycInt p) =
    algebraMap (CycInt p) (CycField p)
      (∏ u : (ZMod p)ˣ,
        NumberField.RingOfIntegers.mapRingEquiv ((cycGalEquiv p).symm u).toRingEquiv x)
  have hnormRat : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : CycField p) :=
    Algebra.coe_norm_int x
  have hcast :
      algebraMap (CycInt p) (CycField p) ((Algebra.norm ℤ x : ℤ) : CycInt p) =
        algebraMap ℚ (CycField p) (Algebra.norm ℚ (x : CycField p)) := by
    rw [← hnormRat, map_intCast, map_intCast]
  rw [hcast, Algebra.norm_eq_prod_automorphisms, ← (cycGalEquiv p).symm.toEquiv.prod_comp,
    map_prod]
  refine Finset.prod_congr rfl fun u _ => rfl

/-- `π ∣ x ↔ p ∣ Nm(x)` in `CycInt p` for every odd prime `p`. -/
theorem piElem_dvd_iff_p_dvd_norm {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (x : CycInt p) :
    piElem p ∣ x ↔ (p : ℤ) ∣ Algebra.norm ℤ x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, norm_piElem hodd]
    exact dvd_mul_right _ _
  · intro hpDvd
    have hpiNorm : piElem p ∣ ((Algebra.norm ℤ x : ℤ) : CycInt p) :=
      piElem_dvd_intCast_iff.2 hpDvd
    let galInt : (ZMod p)ˣ → (CycInt p ≃+* CycInt p) :=
      fun u => NumberField.RingOfIntegers.mapRingEquiv ((cycGalEquiv p).symm u).toRingEquiv
    rw [intCast_norm_eq_prod_gal x] at hpiNorm
    obtain ⟨u, _, huDvd⟩ := ((piElem_prime p).dvd_finsetProd_iff _).1 hpiNorm
    rcases huDvd with ⟨q, hq⟩
    have happly : galInt u⁻¹ (galInt u x) = galInt u⁻¹ (piElem p) * galInt u⁻¹ q := by
      rw [hq, map_mul]
    have hcancel : galInt u⁻¹ (galInt u x) = x := by
      apply Subtype.coe_injective
      change (cycGalEquiv p).symm u⁻¹ ((cycGalEquiv p).symm u (x : CycField p)) = (x : CycField p)
      have hmul : (cycGalEquiv p).symm u⁻¹ * (cycGalEquiv p).symm u = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      exact congrFun (congrArg DFunLike.coe hmul) (x : CycField p)
    have hpiImg : piElem p ∣ galInt u⁻¹ (piElem p) := by
      have homegaImg : galInt u⁻¹ (omega p) = omega p ^ (u⁻¹ : (ZMod p)ˣ).val.val := by
        apply Subtype.coe_injective
        change (cycGalEquiv p).symm u⁻¹ (omegaField p) =
          algebraMap (CycInt p) (CycField p) (omega p ^ (u⁻¹ : (ZMod p)ˣ).val.val)
        rw [cycGalEquiv_symm_apply_omegaField, map_pow]
        exact congrArg (· ^ (u⁻¹ : (ZMod p)ˣ).val.val) (omega_coe p).symm
      have hpiEq : galInt u⁻¹ (piElem p) = -(omega p ^ (u⁻¹ : (ZMod p)ˣ).val.val - 1) := by
        unfold piElem
        rw [map_sub, map_one, homegaImg]
        ring
      rw [hpiEq]
      exact (piElem_dvd_omega_pow_sub_one p _).neg_right
    rw [← hcancel, happly]
    exact dvd_mul_of_dvd_left hpiImg _

/-- An element of `CycInt p` with unit `ℤ`-norm (`± 1`) is a global unit in `CycInt p`. -/
theorem isUnit_of_isUnit_norm {p : ℕ} [Fact p.Prime] {x : CycInt p}
    (hnorm : IsUnit (Algebra.norm ℤ x)) : IsUnit x := by
  let galTerm : (ZMod p)ˣ → CycInt p :=
    fun u => NumberField.RingOfIntegers.mapRingEquiv ((cycGalEquiv p).symm u).toRingEquiv x
  have hgalOne : galTerm 1 = x := by
    apply Subtype.coe_injective
    change (cycGalEquiv p).symm 1 (x : CycField p) = (x : CycField p)
    rw [map_one]
    rfl
  have hdvdProd : galTerm 1 ∣ ∏ u : (ZMod p)ˣ, galTerm u :=
    Finset.dvd_prod_of_mem galTerm (Finset.mem_univ (1 : (ZMod p)ˣ))
  have hdvd : x ∣ ((Algebra.norm ℤ x : ℤ) : CycInt p) := by
    rw [hgalOne] at hdvdProd
    rw [intCast_norm_eq_prod_gal x]
    exact hdvdProd
  exact isUnit_of_dvd_unit hdvd (hnorm.map (Int.castRingHom (CycInt p)))

/-- If `p ∣ groupDet F` (for odd prime `p`), then `p ∣ aug F`. -/
theorem p_dvd_aug_of_p_dvd_groupDet {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (F : MetacyclicGroup p → ℤ) (hdvd : (p : ℤ) ∣ groupDet F) :
    (p : ℤ) ∣ aug F := by
  have hpIntPrime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)
  rw [frobenius_factorization F] at hdvd
  rcases hpIntPrime.dvd_or_dvd hdvd with hleft | hdeltaPow
  · rcases hpIntPrime.dvd_or_dvd hleft with haug | hprod
    · exact haug
    · obtain ⟨line, _, hlineNorm⟩ := (hpIntPrime.dvd_finsetProd_iff _).1 hprod
      have hpiLine : piElem p ∣ charLineVal F line :=
        (piElem_dvd_iff_p_dvd_norm hodd _).2 hlineNorm
      have hpiAug : piElem p ∣ (aug F : CycInt p) := by
        have h := dvd_sub hpiLine (piElem_dvd_charLineVal_sub_aug F line)
        simpa using h
      exact piElem_dvd_intCast_iff.1 hpiAug
  · have hdeltaNorm : (p : ℤ) ∣ Algebra.norm ℤ (deltaVal F) := hpIntPrime.dvd_of_dvd_pow hdeltaPow
    have hpiDelta : piElem p ∣ deltaVal F :=
      (piElem_dvd_iff_p_dvd_norm hodd _).2 hdeltaNorm
    have hpiAug : piElem p ∣ (aug F : CycInt p) := by
      have h := dvd_sub hpiDelta (piElem_dvd_deltaVal_sub_aug hodd F)
      simpa using h
    exact piElem_dvd_intCast_iff.1 hpiAug

/-- For any odd prime `p` and `F` with `p ∣ aug F`, there exists a projective line `lineStar`
whose character value is divisible by `π^2`. -/
theorem exists_line_piElem_sq_dvd_charLineVal {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (F : MetacyclicGroup p → ℤ) (haug : (p : ℤ) ∣ aug F) :
    ∃ lineStar : LineP p, piElem p ^ 2 ∣ charLineVal F lineStar := by
  have hpThree : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hpiSqDvdP : piElem p ^ 2 ∣ (p : CycInt p) :=
    (pow_dvd_pow (piElem p) (by omega : 2 ≤ p - 1)).trans (piElem_pow_pred_dvd_p p)
  have hpiSqAug : piElem p ^ 2 ∣ (aug F : CycInt p) := by
    rcases haug with ⟨q, hq⟩
    rw [hq, Int.cast_mul, Int.cast_natCast]
    exact dvd_mul_of_dvd_left hpiSqDvdP _
  -- First-order expansion: `ω^k ≡ 1 - k * π [MOD π^2]`.
  have homegaLin : ∀ k : ℕ,
      piElem p ^ 2 ∣ omega p ^ k - (1 - (k : CycInt p) * piElem p) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        have hstep :
            omega p ^ (m + 1) - (1 - ((m + 1 : ℕ) : CycInt p) * piElem p) =
              omega p * (omega p ^ m - (1 - (m : CycInt p) * piElem p)) +
                (m : CycInt p) * piElem p ^ 2 := by
          have homega : omega p = 1 - piElem p := by unfold piElem; ring
          rw [pow_succ']
          conv_lhs => rhs; rw [Nat.cast_succ]
          calc
            omega p * omega p ^ m - (1 - ((m : CycInt p) + 1) * piElem p)
                = omega p * (omega p ^ m - (1 - (m : CycInt p) * piElem p)) +
                    (omega p - 1 + piElem p) - (m : CycInt p) * (omega p - 1) * piElem p := by ring
            _ = omega p * (omega p ^ m - (1 - (m : CycInt p) * piElem p)) +
                  (m : CycInt p) * piElem p ^ 2 := by rw [homega]; ring
        rw [hstep]
        exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_left _ _)
  let linX : ℤ := ∑ i : ZMod p, ∑ j : ZMod p, (i.val : ℤ) * abelianSum F i j
  let linY : ℤ := ∑ i : ZMod p, ∑ j : ZMod p, (j.val : ℤ) * abelianSum F i j
  have hlinForm : ∀ line : LineP p,
      piElem p ^ 2 ∣
        charLineVal F line +
          piElem p * (((line.vec.1.val : ℤ) * linX + (line.vec.2.val : ℤ) * linY : ℤ) : CycInt p) := by
    intro line
    have hmain :
        piElem p ^ 2 ∣
          (charLineVal F line - (aug F : CycInt p)) +
            piElem p *
              ∑ i : ZMod p, ∑ j : ZMod p,
                (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) := by
      unfold charLineVal charVal
      rw [aug_eq_sum_abelianSum]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun j _ => ?_
      have hfact :
          (abelianSum F i j : CycInt p) * omega p ^ (line.vec.1 * i + line.vec.2 * j).val -
              (abelianSum F i j : CycInt p) +
              piElem p * ((abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p)) =
            (abelianSum F i j : CycInt p) *
              (omega p ^ (line.vec.1 * i + line.vec.2 * j).val -
                (1 - ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) * piElem p)) := by ring
      rw [hfact]
      exact dvd_mul_of_dvd_right (homegaLin _) _
    have hmodLin :
        piElem p ∣
          (((line.vec.1.val : ℤ) * linX + (line.vec.2.val : ℤ) * linY : ℤ) : CycInt p) -
            ∑ i : ZMod p, ∑ j : ZMod p,
              (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) := by
      have hcastSum :
          ∑ i : ZMod p, ∑ j : ZMod p,
              (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) =
            ((∑ i : ZMod p, ∑ j : ZMod p,
                abelianSum F i j * ((line.vec.1 * i + line.vec.2 * j).val : ℤ) : ℤ) : CycInt p) := by
        push_cast; rfl
      rw [hcastSum, ← Int.cast_sub]
      apply piElem_dvd_intCast_iff.2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [linX, linY]
      push_cast
      simp only [ZMod.natCast_zmod_val, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => by ring
    have hstepA :
        piElem p ^ 2 ∣
          charLineVal F line +
            piElem p *
              ∑ i : ZMod p, ∑ j : ZMod p,
                (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) := by
      have h := dvd_add hmain hpiSqAug
      have heq :
          charLineVal F line - (aug F : CycInt p) +
              piElem p *
                ∑ i : ZMod p, ∑ j : ZMod p,
                  (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) +
              (aug F : CycInt p) =
            charLineVal F line +
              piElem p *
                ∑ i : ZMod p, ∑ j : ZMod p,
                  (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) := by
        ring
      rwa [heq] at h
    have hstepB :
        piElem p ^ 2 ∣
          piElem p *
            ((((line.vec.1.val : ℤ) * linX + (line.vec.2.val : ℤ) * linY : ℤ) : CycInt p) -
              ∑ i : ZMod p, ∑ j : ZMod p,
                (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p)) := by
      rw [pow_two]
      exact mul_dvd_mul_left (piElem p) hmodLin
    have hcomb := dvd_add hstepA hstepB
    have hsimp :
        charLineVal F line +
            piElem p *
              ∑ i : ZMod p, ∑ j : ZMod p,
                (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p) +
            piElem p *
              ((((line.vec.1.val : ℤ) * linX + (line.vec.2.val : ℤ) * linY : ℤ) : CycInt p) -
                ∑ i : ZMod p, ∑ j : ZMod p,
                  (abelianSum F i j : CycInt p) * ((line.vec.1 * i + line.vec.2 * j).val : CycInt p)) =
          charLineVal F line +
            piElem p * (((line.vec.1.val : ℤ) * linX + (line.vec.2.val : ℤ) * linY : ℤ) : CycInt p) := by
      ring
    rwa [hsimp] at hcomb
  -- Pick `lineStar` where the linear form vanishes modulo `p`.
  by_cases hlinX : (p : ℤ) ∣ linX
  · refine ⟨LineP.inf, ?_⟩
    have hlinZero :
        (p : ℤ) ∣
          ((LineP.inf : LineP p).vec.1.val : ℤ) * linX +
            ((LineP.inf : LineP p).vec.2.val : ℤ) * linY := by
      simp only [LineP.vec, ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]
      exact dvd_mul_of_dvd_right hlinX _
    have hpiTerm :
        piElem p ^ 2 ∣
          piElem p *
            ((((LineP.inf : LineP p).vec.1.val : ℤ) * linX +
              ((LineP.inf : LineP p).vec.2.val : ℤ) * linY : ℤ) : CycInt p) := by
      rw [pow_two]
      exact mul_dvd_mul_left (piElem p) (piElem_dvd_intCast_iff.2 hlinZero)
    have h := dvd_sub (hlinForm LineP.inf) hpiTerm
    simpa using h
  · let slope : ZMod p := -(linY : ZMod p) * (linX : ZMod p)⁻¹
    refine ⟨LineP.affine slope, ?_⟩
    have hlinXNe : (linX : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd linX p).1 hlinX
    have hlinZero :
        (p : ℤ) ∣
          ((LineP.affine slope).vec.1.val : ℤ) * linX + ((LineP.affine slope).vec.2.val : ℤ) * linY := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [LineP.vec, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        one_mul]
      dsimp only [slope]
      rw [mul_assoc, inv_mul_cancel₀ hlinXNe, mul_one, neg_add_cancel]
    have hpiTerm :
        piElem p ^ 2 ∣
          piElem p *
            ((((LineP.affine slope).vec.1.val : ℤ) * linX +
              ((LineP.affine slope).vec.2.val : ℤ) * linY : ℤ) : CycInt p) := by
      rw [pow_two]
      exact mul_dvd_mul_left (piElem p) (piElem_dvd_intCast_iff.2 hlinZero)
    have h := dvd_sub (hlinForm (LineP.affine slope)) hpiTerm
    simpa using h

/-! ### Headline Theorem 1: Divisibility threshold `p^(2*p + 3)` (Panraksa Theorem A(c)) -/

/-- **Divisibility Threshold** (Panraksa Theorem A(c)): for every odd prime `p` and every
`F : MetacyclicGroup p → ℤ`, if `p ∣ groupDet F`, then `p^(2*p + 3) ∣ groupDet F`. -/
theorem dvd_pow_two_mul_add_three_of_dvd_groupDet {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (F : MetacyclicGroup p → ℤ) (hdvd : (p : ℤ) ∣ groupDet F) :
    (p : ℤ) ^ (2 * p + 3) ∣ groupDet F := by
  have haug : (p : ℤ) ∣ aug F := p_dvd_aug_of_p_dvd_groupDet hodd F hdvd
  obtain ⟨lineStar, hlineStarSq⟩ := exists_line_piElem_sq_dvd_charLineVal hodd F haug
  have hpiAll : ∀ line : LineP p, piElem p ∣ charLineVal F line := fun line => by
    have h := dvd_add (piElem_dvd_charLineVal_sub_aug F line) (piElem_dvd_intCast_iff.2 haug)
    simpa using h
  have hpiDelta : piElem p ∣ deltaVal F := by
    have h := dvd_add (piElem_dvd_deltaVal_sub_aug hodd F) (piElem_dvd_intCast_iff.2 haug)
    simpa using h
  have hnormStar : (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (charLineVal F lineStar) := by
    rcases hlineStarSq with ⟨ηStar, hηStar⟩
    rw [hηStar, map_mul, map_pow, norm_piElem hodd]
    exact dvd_mul_right _ _
  have hnormOther : ∀ line ∈ Finset.univ.erase lineStar,
      (p : ℤ) ∣ Algebra.norm ℤ (charLineVal F line) := fun line _ =>
    (piElem_dvd_iff_p_dvd_norm hodd _).1 (hpiAll line)
  have hnormProdOther :
      (p : ℤ) ^ p ∣ ∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (charLineVal F line) := by
    have hcard : (Finset.univ.erase lineStar).card = p := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, LineP.card_eq p]
      omega
    have hpow : (p : ℤ) ^ p = ∏ _line ∈ Finset.univ.erase lineStar, (p : ℤ) := by
      rw [Finset.prod_const, hcard]
    rw [hpow]
    exact Finset.prod_dvd_prod_of_dvd _ _ hnormOther
  have hnormLines :
      (p : ℤ) ^ (p + 2) ∣ ∏ line : LineP p, Algebra.norm ℤ (charLineVal F line) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ lineStar), add_comm, pow_add]
    exact mul_dvd_mul hnormStar hnormProdOther
  have hnormDelta : (p : ℤ) ^ p ∣ (Algebra.norm ℤ (deltaVal F)) ^ p :=
    pow_dvd_pow_of_dvd ((piElem_dvd_iff_p_dvd_norm hodd _).1 hpiDelta) p
  rw [frobenius_factorization F]
  have hexp : (p : ℤ) ^ (2 * p + 3) = (p : ℤ) * (p : ℤ) ^ (p + 2) * (p : ℤ) ^ p := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hexp]
  exact mul_dvd_mul (mul_dvd_mul haug hnormLines) hnormDelta

/-! ### Headline Theorems 2 & 3: Exclusion of `± p^(2*p + 3)` for every prime `p ≥ 5` -/

/-- Unified sign-polymorphic exclusion: for every prime `p ≥ 5` and `sign ∈ {1, -1}`,
no `F : MetacyclicGroup p → ℤ` satisfies `groupDet F = sign * p^(2*p + 3)`. -/
theorem groupDet_ne_sign_mul_pow_two_mul_add_three {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p)
    (F : MetacyclicGroup p → ℤ) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1) :
    groupDet F ≠ sign * (p : ℤ) ^ (2 * p + 3) := by
  intro hdetEq
  have hodd : p ≠ 2 := by omega
  have hpPos : 0 < p := (Fact.out : p.Prime).pos
  have hpDvdDet : (p : ℤ) ∣ groupDet F := by
    rw [hdetEq]
    exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
  -- Step 1: Extract the minimal `p`- and `π`-factors.
  have haugDvd : (p : ℤ) ∣ aug F := p_dvd_aug_of_p_dvd_groupDet hodd F hpDvdDet
  rcases haugDvd with ⟨r, hr⟩
  obtain ⟨lineStar, ηStar, hlineStarEq⟩ :=
    exists_line_piElem_sq_dvd_charLineVal hodd F ⟨r, hr⟩
  have hpiAll : ∀ line : LineP p, ∃ η : CycInt p, charLineVal F line = piElem p * η := fun line => by
    have h : piElem p ∣ charLineVal F line := by
      simpa using dvd_add (piElem_dvd_charLineVal_sub_aug F line) (piElem_dvd_intCast_iff.2 ⟨r, hr⟩)
    exact h
  let ηLine : LineP p → CycInt p := fun line => (hpiAll line).choose
  have hηLineEq : ∀ line : LineP p, charLineVal F line = piElem p * ηLine line :=
    fun line => (hpiAll line).choose_spec
  have hpiDelta : piElem p ∣ deltaVal F := by
    have h := dvd_add (piElem_dvd_deltaVal_sub_aug hodd F) (piElem_dvd_intCast_iff.2 ⟨r, hr⟩)
    simpa using h
  rcases hpiDelta with ⟨η, hηEq⟩
  -- Step 2: Cancel `p^(2*p + 3)` from Frobenius factorization to prove `r`, `η`, and `ηLine L` (`L ≠ lineStar`) are units!
  have hfactProd :
      sign * (p : ℤ) ^ (2 * p + 3) =
        (p : ℤ) ^ (2 * p + 3) *
          (r * Algebra.norm ℤ ηStar *
            (∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line)) *
            Algebra.norm ℤ η ^ p) := by
    rw [← hdetEq, frobenius_factorization F, hr, hηEq, map_mul, norm_piElem hodd, mul_pow,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ lineStar), hlineStarEq, map_mul, map_pow,
      norm_piElem hodd]
    have hother :
        ∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (charLineVal F line) =
          (p : ℤ) ^ p * ∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line) := by
      have hcard : (Finset.univ.erase lineStar).card = p := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, LineP.card_eq p]
        omega
      calc
        ∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (charLineVal F line)
            = ∏ line ∈ Finset.univ.erase lineStar, ((p : ℤ) * Algebra.norm ℤ (ηLine line)) := by
              refine Finset.prod_congr rfl fun line _ => ?_
              rw [hηLineEq line, map_mul, norm_piElem hodd]
        _ = (∏ _line ∈ Finset.univ.erase lineStar, (p : ℤ)) *
              ∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line) :=
            Finset.prod_mul_distrib
        _ = (p : ℤ) ^ p * ∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line) := by
            rw [Finset.prod_const, hcard]
    rw [hother]
    have hpowEq : (p : ℤ) * ((p : ℤ) ^ 2 * (p : ℤ) ^ p) * (p : ℤ) ^ p = (p : ℤ) ^ (2 * p + 3) := by
      rw [← pow_add, ← pow_succ', ← pow_add]
      congr 1
      omega
    calc
      (p : ℤ) * r *
          ((p : ℤ) ^ 2 * Algebra.norm ℤ ηStar *
            ((p : ℤ) ^ p * ∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line))) *
          ((p : ℤ) ^ p * Algebra.norm ℤ η ^ p)
          = ((p : ℤ) * ((p : ℤ) ^ 2 * (p : ℤ) ^ p) * (p : ℤ) ^ p) *
              (r * Algebra.norm ℤ ηStar *
                (∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line)) *
                Algebra.norm ℤ η ^ p) := by ring
      _ = (p : ℤ) ^ (2 * p + 3) *
            (r * Algebra.norm ℤ ηStar *
              (∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line)) *
              Algebra.norm ℤ η ^ p) := by rw [hpowEq]
  have hpowNe : (p : ℤ) ^ (2 * p + 3) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hunitProdEq :
      r * Algebra.norm ℤ ηStar *
        (∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line)) *
        Algebra.norm ℤ η ^ p = sign := by
    apply mul_left_cancel₀ hpowNe
    rw [← hfactProd, mul_comm]
  have hsignUnit : IsUnit sign := by
    rcases hsign with rfl | rfl
    · exact isUnit_one
    · exact isUnit_one.neg
  have hprodUnit :
      IsUnit (r * Algebra.norm ℤ ηStar *
        (∏ line ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine line)) *
        Algebra.norm ℤ η ^ p) := by
    rw [hunitProdEq]; exact hsignUnit
  have hrUnit : IsUnit r :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hprodUnit))
  have hηUnit : IsUnit η := by
    have hpowUnit : IsUnit (Algebra.norm ℤ η ^ p) := isUnit_of_mul_isUnit_right hprodUnit
    exact isUnit_of_isUnit_norm ((isUnit_pow_iff (Fact.out : p.Prime).ne_zero).1 hpowUnit)
  have hηLineUnit : ∀ line : LineP p, line ≠ lineStar → IsUnit (ηLine line) := by
    intro line hne
    have hprodLines : IsUnit (∏ l ∈ Finset.univ.erase lineStar, Algebra.norm ℤ (ηLine l)) :=
      isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hprodUnit)
    have hmem : line ∈ Finset.univ.erase lineStar :=
      Finset.mem_erase.2 ⟨hne, Finset.mem_univ line⟩
    have hnormLine : IsUnit (Algebra.norm ℤ (ηLine line)) := by
      rw [← Finset.mul_prod_erase _ _ hmem] at hprodLines
      exact isUnit_of_mul_isUnit_left hprodLines
    exact isUnit_of_isUnit_norm hnormLine
  -- Step 3: Character orthogonality + Kronecker trace vanishing + Wolstenholme ⇒ `p^2 ∣ thetaVal F`!
  have hthetaDiv : (p : ℤ) ^ 2 ∣ thetaVal F := by
    have horth := p_sq_mul_thetaVal_eq F
    have hfourDvd : (p : ℤ) ^ 4 ∣ (p : ℤ) ^ 2 * thetaVal F := by
      rw [horth, ← Finset.add_sum_erase _ _ (Finset.mem_univ lineStar)]
      have haugPow : (p : ℤ) ^ 4 ∣ aug F ^ p := by
        rw [hr, mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : 4 ≤ p)) _
      have hstarTr : (p : ℤ) ^ 4 ∣ Algebra.trace ℤ (CycInt p) (charLineVal F lineStar ^ p) := by
        rw [hlineStarEq]
        exact p_pow_four_dvd_trace_piElem_sq_mul_pow hpGe ηStar
      have hotherTr :
          ∑ line ∈ Finset.univ.erase lineStar,
            Algebra.trace ℤ (CycInt p) (charLineVal F line ^ p) = 0 := by
        refine Finset.sum_eq_zero fun line hmem => ?_
        rw [hηLineEq line]
        exact trace_piElem_mul_unit_pow_eq_zero hodd (hηLineUnit line (Finset.mem_erase.1 hmem).1)
      rw [hotherTr, add_zero]
      exact dvd_add haugPow hstarTr
    rcases hfourDvd with ⟨q, hq⟩
    have hpSqNe : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ hpSqNe
    calc
      (p : ℤ) ^ 2 * thetaVal F = (p : ℤ) ^ 4 * q := hq
      _ = (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 * q) := by ring
  -- Step 4: Drop `thetaVal F` from `piElem_pow_prime_dvd_deltaVal_sub` (since `π^p ∣ p^2 ∣ thetaVal F`).
  have hpiTheta : piElem p ^ p ∣ (thetaVal F : CycInt p) := by
    rcases hthetaDiv with ⟨q, hq⟩
    rw [hq, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact dvd_mul_of_dvd_left (piElem_pow_prime_dvd_p_sq p) _
  have hshiftDvd :
      piElem p ^ p ∣ piElem p * η - (charLineVal F LineP.inf - ((p * r : ℤ) : CycInt p)) := by
    have hnewt := piElem_pow_prime_dvd_deltaVal_sub hodd F
    rw [hηEq, hr] at hnewt
    have hcomb := dvd_add hnewt hpiTheta
    have hsimp :
        piElem p * η - (charLineVal F LineP.inf + (thetaVal F : CycInt p) - ((p * r : ℤ) : CycInt p)) +
            (thetaVal F : CycInt p) =
          piElem p * η - (charLineVal F LineP.inf - ((p * r : ℤ) : CycInt p)) := by ring
    rwa [hsimp] at hcomb
  -- Step 5: Split on `lineStar = LineP.inf` vs `lineStar ≠ LineP.inf` — both reach immediate contradiction!
  by_cases hstarInf : lineStar = LineP.inf
  · -- Case 1: `lineStar = LineP.inf` ⇒ `π^2 ∣ π * η` ⇒ `π ∣ η`, contradicting `IsUnit η`!
    have hpiSqInf : piElem p ^ 2 ∣ charLineVal F LineP.inf := by
      rw [← hstarInf, hlineStarEq]
      exact dvd_mul_right _ _
    have hpiSqShift : piElem p ^ 2 ∣ piElem p * η - (charLineVal F LineP.inf - ((p * r : ℤ) : CycInt p)) :=
      (pow_dvd_pow (piElem p) (by omega : 2 ≤ p)).trans hshiftDvd
    have hpiSqPR : piElem p ^ 2 ∣ ((p * r : ℤ) : CycInt p) := by
      rw [Int.cast_mul, Int.cast_natCast]
      exact dvd_mul_of_dvd_left
        ((pow_dvd_pow (piElem p) (by omega : 2 ≤ p - 1)).trans (piElem_pow_pred_dvd_p p)) _
    have hpiSqEta : piElem p ^ 2 ∣ piElem p * η := by
      have h := dvd_add hpiSqShift (dvd_sub hpiSqInf hpiSqPR)
      simpa using h
    rcases hpiSqEta with ⟨q, hq⟩
    have hpiDvdEta : piElem p ∣ η := by
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ (piElem_ne_zero p)
      calc
        piElem p * η = piElem p ^ 2 * q := hq
        _ = piElem p * (piElem p * q) := by ring
    exact piElem_not_isUnit p (isUnit_of_dvd_unit hpiDvdEta hηUnit)
  · -- Case 2: `lineStar ≠ LineP.inf` ⇒ `ηLine LineP.inf` is a unit, so `p ∣ r`, contradicting `IsUnit r`!
    have hηInfUnit : IsUnit (ηLine LineP.inf) := hηLineUnit LineP.inf (Ne.symm hstarInf)
    rw [hηLineEq LineP.inf] at hshiftDvd
    have hpDvdR : (p : ℤ) ∣ r :=
      p_dvd_of_piElem_pow_prime_dvd_unit_shift hpGe hηUnit hηInfUnit hshiftDvd
    have hpUnit : IsUnit (p : ℤ) := isUnit_of_dvd_unit hpDvdR hrUnit
    exact (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_isUnit hpUnit

/-- **Main Exclusion Theorem (Positive Sign)**: for every prime `p ≥ 5`, `(p : ℤ)^(2*p + 3)` is
not an integer group determinant of `C_{p^2} ⋊ C_p`. -/
theorem not_isGroupDeterminant_pow_two_mul_add_three {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p) :
    ¬ IsGroupDeterminant p ((p : ℤ) ^ (2 * p + 3)) := by
  rintro ⟨F, hF⟩
  exact groupDet_ne_sign_mul_pow_two_mul_add_three hpGe F 1 (Or.inl rfl) (by simpa using hF)

/-- **Main Exclusion Theorem (Negative Sign)**: for every prime `p ≥ 5`, `-((p : ℤ)^(2*p + 3))` is
not an integer group determinant of `C_{p^2} ⋊ C_p`. -/
theorem not_isGroupDeterminant_neg_pow_two_mul_add_three {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p) :
    ¬ IsGroupDeterminant p (-((p : ℤ) ^ (2 * p + 3))) := by
  rintro ⟨F, hF⟩
  exact groupDet_ne_sign_mul_pow_two_mul_add_three hpGe F (-1) (Or.inr rfl) (by simpa using hF)


/-- Proof of `MetacyclicGroupDeterminantMinimalPrimePowerExcluded`. -/
theorem metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved :
    MetacyclicGroupDeterminantMinimalPrimePowerExcluded :=
  fun _ _ hpGe =>
    ⟨not_isGroupDeterminant_pow_two_mul_add_three hpGe,
     not_isGroupDeterminant_neg_pow_two_mul_add_three hpGe⟩

/-- Proof of `MetacyclicGroupDeterminantDivisibilityThreshold`. -/
theorem metacyclicGroupDeterminantDivisibilityThreshold_proved :
    MetacyclicGroupDeterminantDivisibilityThreshold :=
  fun _ _ hodd F hdvd => dvd_pow_two_mul_add_three_of_dvd_groupDet hodd F hdvd

end MetacyclicGroupDeterminants
