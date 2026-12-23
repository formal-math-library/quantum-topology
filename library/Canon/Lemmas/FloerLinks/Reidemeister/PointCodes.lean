/-
Integer points as natural numbers.
-/
import Mathlib.Data.Nat.Pairing

/-!
# Codes of integer points

The kernel compares natural numbers much faster than pairs of integers, so points that are compared
often are coded.

* `FloerLinks.pointCode`: the code of a point.
-/

namespace FloerLinks

/-- An integer as a natural number. -/
def intCode : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- An integer point as a natural number. -/
def pointCode (z : ℤ × ℤ) : ℕ := Nat.pair (intCode z.1) (intCode z.2)

/-- Different points have different codes. -/
theorem pointCode_injective : Function.Injective pointCode := by
  have h : Function.Injective intCode := by
    rintro (m | m) (n | n) h <;> simp only [intCode] at h
    exacts [by rw [show m = n by omega], by omega, by omega, by rw [show m = n by omega]]
  exact fun z w e => Prod.ext (h (Nat.pair_eq_pair.1 e).1) (h (Nat.pair_eq_pair.1 e).2)

end FloerLinks
