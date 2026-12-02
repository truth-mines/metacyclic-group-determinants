module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Integer Group Determinants for the Metacyclic Group `C_{p^2} ⋊ C_p`

This challenge states six theorems resolving the Section 8 open question of Chatchawan Panraksa,
*Integer group determinants for the metacyclic group `C_{p^2} ⋊ C_p`* (`arXiv:2611.38870`,
November 2026), together with the divisibility threshold of Theorem A(c):

1. `MetacyclicGroupDeterminants.dvd_pow_two_mul_add_three_of_dvd_groupDet`
2. `MetacyclicGroupDeterminants.groupDet_ne_sign_mul_pow_two_mul_add_three`
3. `MetacyclicGroupDeterminants.not_isGroupDeterminant_pow_two_mul_add_three`
4. `MetacyclicGroupDeterminants.not_isGroupDeterminant_neg_pow_two_mul_add_three`
5. `MetacyclicGroupDeterminants.metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved`
6. `MetacyclicGroupDeterminants.metacyclicGroupDeterminantDivisibilityThreshold_proved`
-/

set_option autoImplicit false

@[expose] public section

namespace MetacyclicGroupDeterminants

/-- The nonabelian metacyclic group `C_{p^2} ⋊ C_p` of order `p^3` and exponent `p^2`,
represented by pairs `(a, b) ∈ ZMod (p^2) × ZMod p` with twisted multiplication
`(a, b) * (c, d) = (a + (1 + p)^b * c, b + d)`. -/
structure MetacyclicGroup (p : ℕ) where
  fst : ZMod (p ^ 2)
  snd : ZMod p

namespace MetacyclicGroup

@[ext]
theorem ext {p : ℕ} {a b : MetacyclicGroup p} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b :=
  MetacyclicGroup.casesOn a
    (fun _ _ => MetacyclicGroup.casesOn b (fun _ _ h1 h2 => congrArg₂ MetacyclicGroup.mk h1 h2))
    h1 h2

/-- Underlying equivalence with the product `ZMod (p^2) × ZMod p`. -/
def toProdEquiv (p : ℕ) : MetacyclicGroup p ≃ ZMod (p ^ 2) × ZMod p where
  toFun g := (g.fst, g.snd)
  invFun pair := ⟨pair.1, pair.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEq (p : ℕ) : DecidableEq (MetacyclicGroup p) :=
  (toProdEquiv p).injective.decidableEq

instance instFintype (p : ℕ) [NeZero p] : Fintype (MetacyclicGroup p) :=
  letI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
  Fintype.ofEquiv (ZMod (p ^ 2) × ZMod p) (toProdEquiv p).symm

/-- The twisting factor `(1 + p)^n` in `ZMod (p^2)` simplifies to `1 + n * p`. -/
theorem one_add_p_pow (p n : ℕ) :
    (1 + (p : ZMod (p ^ 2))) ^ n = 1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
        simpa [pow_two, Nat.cast_mul] using hcast
      rw [pow_succ (1 + (p : ZMod (p ^ 2))) k, ih]
      push_cast
      calc
        (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2)))
            = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) +
              (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
        _ = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) := by rw [hpSq, mul_zero, add_zero]

/-- `(1 + p)^p = 1` in `ZMod (p^2)`. -/
theorem one_add_p_pow_prime (p : ℕ) :
    (1 + (p : ZMod (p ^ 2))) ^ p = 1 := by
  rw [one_add_p_pow]
  have hpSq : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have hcast : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    simpa [pow_two, Nat.cast_mul] using hcast
  rw [hpSq, add_zero]

/-- The automorphism factor `twist p b = (1 + p)^(b.val)` in `ZMod (p^2)`. -/
def twist (p : ℕ) (b : ZMod p) : ZMod (p ^ 2) :=
  (1 + (p : ZMod (p ^ 2))) ^ b.val

theorem twist_zero (p : ℕ) : twist p 0 = 1 := by
  simp [twist]

theorem twist_add (p : ℕ) [NeZero p] (b d : ZMod p) :
    twist p (b + d) = twist p b * twist p d := by
  unfold twist
  rw [← pow_add, ZMod.val_add]
  have hmod : (b.val + d.val) % p + p * ((b.val + d.val) / p) = b.val + d.val :=
    Nat.mod_add_div (b.val + d.val) p
  conv_rhs => rw [← hmod, pow_add, pow_mul, one_add_p_pow_prime, one_pow, mul_one]

theorem twist_neg_mul (p : ℕ) [NeZero p] (b : ZMod p) :
    twist p (-b) * twist p b = 1 := by
  rw [← twist_add, neg_add_cancel, twist_zero]

theorem twist_mul_neg (p : ℕ) [NeZero p] (b : ZMod p) :
    twist p b * twist p (-b) = 1 := by
  rw [← twist_add, add_neg_cancel, twist_zero]

instance instOne (p : ℕ) : One (MetacyclicGroup p) := ⟨⟨0, 0⟩⟩

instance instMul (p : ℕ) : Mul (MetacyclicGroup p) :=
  ⟨fun left right => ⟨left.fst + twist p left.snd * right.fst, left.snd + right.snd⟩⟩

instance instInv (p : ℕ) : Inv (MetacyclicGroup p) :=
  ⟨fun elem => ⟨-(twist p (-elem.snd) * elem.fst), -elem.snd⟩⟩

@[simp] theorem one_fst (p : ℕ) : (1 : MetacyclicGroup p).fst = 0 := rfl
@[simp] theorem one_snd (p : ℕ) : (1 : MetacyclicGroup p).snd = 0 := rfl

@[simp] theorem mul_fst (p : ℕ) (left right : MetacyclicGroup p) :
    (left * right).fst = left.fst + twist p left.snd * right.fst := rfl

@[simp] theorem mul_snd (p : ℕ) (left right : MetacyclicGroup p) :
    (left * right).snd = left.snd + right.snd := rfl

@[simp] theorem inv_fst (p : ℕ) (elem : MetacyclicGroup p) :
    elem⁻¹.fst = -(twist p (-elem.snd) * elem.fst) := rfl

@[simp] theorem inv_snd (p : ℕ) (elem : MetacyclicGroup p) :
    elem⁻¹.snd = -elem.snd := rfl

theorem mul_assoc_aux (p : ℕ) [NeZero p] (left mid right : MetacyclicGroup p) :
    left * mid * right = left * (mid * right) := by
  ext
  · simp only [mul_fst, mul_snd, twist_add]
    ring
  · simp [add_assoc]

theorem one_mul_aux (p : ℕ) (elem : MetacyclicGroup p) :
    (1 : MetacyclicGroup p) * elem = elem := by
  ext
  · simp [twist_zero]
  · simp

theorem mul_one_aux (p : ℕ) (elem : MetacyclicGroup p) :
    elem * (1 : MetacyclicGroup p) = elem := by
  ext
  · simp
  · simp

theorem inv_mul_cancel_aux (p : ℕ) (elem : MetacyclicGroup p) :
    elem⁻¹ * elem = 1 := by
  ext
  · simp
  · simp

instance instGroup (p : ℕ) [NeZero p] : Group (MetacyclicGroup p) where
  mul_assoc := mul_assoc_aux p
  one_mul := one_mul_aux p
  mul_one := mul_one_aux p
  inv_mul_cancel := inv_mul_cancel_aux p

end MetacyclicGroup

/-- The integral group matrix `(F (g * h⁻¹))_{g, h}` of `F : MetacyclicGroup p → ℤ`. -/
def groupMatrix {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) :
    Matrix (MetacyclicGroup p) (MetacyclicGroup p) ℤ :=
  fun row col => F (row * col⁻¹)

/-- The integer group determinant `D_{G_p}(F) = det (F (g * h⁻¹))`. -/
def groupDet {p : ℕ} [NeZero p] (F : MetacyclicGroup p → ℤ) : ℤ :=
  Matrix.det (groupMatrix F)

/-- Predicate asserting that `m ∈ ℤ` occurs as an integer group determinant of `G_p`. -/
def IsGroupDeterminant (p : ℕ) [Fact p.Prime] (m : ℤ) : Prop :=
  ∃ F : MetacyclicGroup p → ℤ, groupDet F = m

/-- Uniform-`p` resolution of the Section 8 open question of Panraksa (`arXiv:2611.38870`):
for every prime `p ≥ 5`, neither `(p : ℤ)^(2*p + 3)` nor `-((p : ℤ)^(2*p + 3))` is an integer
group determinant of `G_p = C_{p^2} ⋊ C_p`. -/
def MetacyclicGroupDeterminantMinimalPrimePowerExcluded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ¬ IsGroupDeterminant p ((p : ℤ) ^ (2 * p + 3)) ∧
    ¬ IsGroupDeterminant p (-((p : ℤ) ^ (2 * p + 3)))

/-- Divisibility threshold theorem (Panraksa `arXiv:2611.38870`, Theorem A(c)):
for every odd prime `p`, every integer group determinant of `G_p = C_{p^2} ⋊ C_p` divisible by
`p` is divisible by `p^(2*p + 3)`. -/
def MetacyclicGroupDeterminantDivisibilityThreshold : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ F : MetacyclicGroup p → ℤ,
      (p : ℤ) ∣ groupDet F → (p : ℤ) ^ (2 * p + 3) ∣ groupDet F

section HeadlineTheorems

/-- **Divisibility Threshold** (Panraksa Theorem A(c)): for every odd prime `p` and every
`F : MetacyclicGroup p → ℤ`, if `p ∣ groupDet F`, then `p^(2*p + 3) ∣ groupDet F`. -/
theorem dvd_pow_two_mul_add_three_of_dvd_groupDet {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (F : MetacyclicGroup p → ℤ) (hdvd : (p : ℤ) ∣ groupDet F) :
    (p : ℤ) ^ (2 * p + 3) ∣ groupDet F := by
  sorry

/-- Unified sign-polymorphic exclusion: for every prime `p ≥ 5` and `sign ∈ {1, -1}`,
no `F : MetacyclicGroup p → ℤ` satisfies `groupDet F = sign * p^(2*p + 3)`. -/
theorem groupDet_ne_sign_mul_pow_two_mul_add_three {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p)
    (F : MetacyclicGroup p → ℤ) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1) :
    groupDet F ≠ sign * (p : ℤ) ^ (2 * p + 3) := by
  sorry

/-- **Main Exclusion Theorem (Positive Sign)**: for every prime `p ≥ 5`, `(p : ℤ)^(2*p + 3)` is
not an integer group determinant of `C_{p^2} ⋊ C_p`. -/
theorem not_isGroupDeterminant_pow_two_mul_add_three {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p) :
    ¬ IsGroupDeterminant p ((p : ℤ) ^ (2 * p + 3)) := by
  sorry

/-- **Main Exclusion Theorem (Negative Sign)**: for every prime `p ≥ 5`, `-((p : ℤ)^(2*p + 3))` is
not an integer group determinant of `C_{p^2} ⋊ C_p`. -/
theorem not_isGroupDeterminant_neg_pow_two_mul_add_three {p : ℕ} [Fact p.Prime] (hpGe : 5 ≤ p) :
    ¬ IsGroupDeterminant p (-((p : ℤ) ^ (2 * p + 3))) := by
  sorry

/-- Proof of `MetacyclicGroupDeterminantMinimalPrimePowerExcluded`. -/
theorem metacyclicGroupDeterminantMinimalPrimePowerExcluded_proved :
    MetacyclicGroupDeterminantMinimalPrimePowerExcluded := by
  sorry

/-- Proof of `MetacyclicGroupDeterminantDivisibilityThreshold`. -/
theorem metacyclicGroupDeterminantDivisibilityThreshold_proved :
    MetacyclicGroupDeterminantDivisibilityThreshold := by
  sorry

end HeadlineTheorems

end MetacyclicGroupDeterminants
