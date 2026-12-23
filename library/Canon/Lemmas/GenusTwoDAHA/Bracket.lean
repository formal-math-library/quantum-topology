/-
The q-commutator in an algebra, with braid identities in a group.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module

/-!
# The q-commutator

For `r` in the ground field the q-commutator of `x` and `y` is
`(r x y - r⁻¹ y x) / (r² - r⁻²)`. The identities used for the twists of the genus two spherical
DAHA are the exchange and reassociation rules for two arguments that commute, and two expressions
for the full twist of the braid group on four strands.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R] {r : K}

/-- The q-commutator `(r x y - r⁻¹ y x) / (r² - r⁻²)`. -/
def qBracket (r : K) (x y : R) : R :=
  (r ^ 2 - r⁻¹ ^ 2)⁻¹ • (r • (x * y) - r⁻¹ • (y * x))

/-- Algebra equivalences respect the q-commutator. -/
@[simp] theorem map_qBracket {S : Type*} [Ring S] [Algebra K S] {F : Type*} [FunLike F R S]
    [AlgHomClass F K R S] (f : F) (x y : R) :
    f (qBracket r x y) = qBracket r (f x) (f y) := by
  simp [qBracket]

/-- The q-commutators with two commuting elements can be taken in either order. -/
theorem qBracket_right_comm {x y w : R} (h : Commute y w) :
    qBracket r (qBracket r x y) w = qBracket r (qBracket r x w) y := by
  have h₁ : y * w = w * y := h.eq
  have e₁ : x * (y * w) = x * (w * y) := by rw [h₁]
  have e₂ : w * (y * x) = y * (w * x) := by rw [← mul_assoc, ← mul_assoc, h₁]
  simp only [qBracket, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, smul_sub, e₁,
    e₂]
  module

/-- A q-commutator whose outer arguments commute can be reassociated. -/
theorem qBracket_assoc {x y w : R} (h : Commute x w) :
    qBracket r (qBracket r x y) w = qBracket r x (qBracket r y w) := by
  have h₁ : x * w = w * x := h.eq
  have e₁ : y * (x * w) = y * (w * x) := by rw [h₁]
  have e₂ : w * (x * y) = x * (w * y) := by rw [← mul_assoc, ← mul_assoc, h₁]
  simp only [qBracket, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, smul_sub, e₁,
    e₂]
  module

/-- The two double q-commutators of one element round another agree. -/
theorem qBracket_flexible (x y : R) :
    qBracket r (qBracket r x y) x = qBracket r x (qBracket r y x) :=
  qBracket_assoc (Commute.refl x)

section Braid

variable {G : Type*} [Group G] {a b c : G}

/-- The full twist of the braid group on four strands, with the first two strands split off. -/
theorem braid_pow_four_left (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    (a * b * c) ^ 4 = (a * b) ^ 3 * (c * b * a * (a * b * c)) := by
  have h₂ : (a * b * c) * (a * b * c) = (a * b) * (a * b) * (c * b) := by
    calc (a * b * c) * (a * b * c) = a * b * (c * a) * (b * c) := by group
      _ = a * b * (a * c) * (b * c) := by rw [hac]
      _ = a * b * a * (c * b * c) := by group
      _ = a * b * a * (b * c * b) := by rw [hbc]
      _ = (a * b) * (a * b) * (c * b) := by group
  have h₃ : (a * b * c) * (a * b * c) * (a * b * c) = (a * b) ^ 3 * (c * b * a) := by
    calc (a * b * c) * (a * b * c) * (a * b * c)
        = (a * b) * (a * b) * (c * b) * (a * b * c) := by rw [h₂]
      _ = (a * b) * (a * b) * c * (b * a * b) * c := by group
      _ = (a * b) * (a * b) * c * (a * b * a) * c := by rw [hab]
      _ = (a * b) * (a * b) * (c * a) * b * (a * c) := by group
      _ = (a * b) * (a * b) * (a * c) * b * (c * a) := by rw [hac]
      _ = (a * b) * (a * b) * a * (c * b * c) * a := by group
      _ = (a * b) * (a * b) * a * (b * c * b) * a := by rw [hbc]
      _ = (a * b) ^ 3 * (c * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc (a * b * c) ^ 4
      = (a * b * c) * (a * b * c) * (a * b * c) * (a * b * c) := by
        simp only [pow_succ, pow_zero, one_mul]
    _ = (a * b) ^ 3 * (c * b * a) * (a * b * c) := by rw [h₃]
    _ = _ := by group

/-- The full twist of the braid group on four strands, with the last two strands split off. -/
theorem braid_pow_four_right (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) :
    (a * b * c) ^ 4 = a * b * c * (c * b * a) * (b * c) ^ 3 := by
  have key := braid_pow_four_left (a := c⁻¹) (b := b⁻¹) (c := a⁻¹)
    (by simpa [mul_assoc] using congrArg Inv.inv hbc.symm)
    (by simpa [mul_assoc] using congrArg Inv.inv hab.symm)
    (by simpa [mul_assoc] using congrArg Inv.inv hac)
  refine inv_injective ?_
  simpa [mul_assoc, ← inv_pow] using key

end Braid

end GenusTwoDAHA
