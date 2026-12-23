/-
The coloured value of the Hopf link is symmetric in the two colours.
-/
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The value of the Hopf link

The coloured bracket of the Hopf link is the value of the unknot of one component times the factor
of a ring around it.  It is, up to a sign, a value of one Chebyshev polynomial, so it does not
change when the two colours are exchanged.

## Main results

* `FurtherNotions.PlumbingWRT.eval_S_mul_eval_S`: a product of values of Chebyshev polynomials.
* `FurtherNotions.PlumbingWRT.unknotValue_mul_ringValue_comm`: the symmetry.
-/

open Polynomial

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {R : Type*} [CommRing R]

/-- The product of a value of a Chebyshev polynomial at `-x - y`, where `x y = 1`, with the sum
`x ^ m + y ^ m` of two powers. -/
theorem add_pow_mul_eval_S {x y : R} (h : x * y = 1) (m : ℕ) (n : ℤ) :
    (x ^ m + y ^ m) * (Chebyshev.S R n).eval (-x - y) =
      (-1) ^ m * ((Chebyshev.S R (n + m)).eval (-x - y) +
        (Chebyshev.S R (n - m)).eval (-x - y)) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [add_mul]
  | one =>
    have h1 := congrArg (eval (-x - y)) (Chebyshev.S_add_one R n)
    rw [eval_sub, eval_mul, eval_X] at h1
    simp only [Nat.cast_one]
    linear_combination h1
  | more m h0 h1 =>
    have h2 := congrArg (eval (-x - y)) (Chebyshev.S_add_two R (n + m))
    have h3 := congrArg (eval (-x - y)) (Chebyshev.S_sub_two R (n - m))
    rw [eval_sub, eval_mul, eval_X] at h2 h3
    rw [show n + ((m + 2 : ℕ) : ℤ) = n + m + 2 by push_cast; ring,
      show n - ((m + 2 : ℕ) : ℤ) = n - m - 2 by push_cast; ring, h2, h3]
    rw [show n + ((m + 1 : ℕ) : ℤ) = n + m + 1 by push_cast; ring,
      show n - ((m + 1 : ℕ) : ℤ) = n - m - 1 by push_cast; ring] at h1
    linear_combination (x + y) * h1 - h0 -
      (x ^ m + y ^ m) * (Chebyshev.S R n).eval (-x - y) * h

/-- The value `S_a(-x - y) S_b(-x ^ (a + 1) - y ^ (a + 1))` of two Chebyshev polynomials, where
`x y = 1`, is a value of one of them. -/
theorem eval_S_mul_eval_S {x y : R} (h : x * y = 1) (a b : ℕ) :
    (Chebyshev.S R a).eval (-x - y) * (Chebyshev.S R b).eval (-(x ^ (a + 1) + y ^ (a + 1))) =
      (-1) ^ (a * b) * (Chebyshev.S R ((a + 1) * (b + 1) - 1)).eval (-x - y) := by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h1 := add_pow_mul_eval_S h (a + 1) a
    rw [show (a : ℤ) - ((a + 1 : ℕ) : ℤ) = -1 by push_cast; ring, Chebyshev.S_neg_one, eval_zero,
      add_zero] at h1
    rw [Nat.cast_one, Chebyshev.S_one, eval_X,
      show ((a : ℤ) + 1) * (1 + 1) - 1 = a + ((a + 1 : ℕ) : ℤ) by push_cast; ring]
    linear_combination -h1
  | more b h0 h1 =>
    have h2 := congrArg (eval (-(x ^ (a + 1) + y ^ (a + 1)))) (Chebyshev.S_add_two R b)
    rw [eval_sub, eval_mul, eval_X] at h2
    have h3 := add_pow_mul_eval_S h (a + 1) (((a : ℤ) + 1) * (b + 1 + 1) - 1)
    rw [show ((a : ℤ) + 1) * (b + 1 + 1) - 1 + ((a + 1 : ℕ) : ℤ) = (a + 1) * (b + 2 + 1) - 1 by
        push_cast; ring,
      show ((a : ℤ) + 1) * (b + 1 + 1) - 1 - ((a + 1 : ℕ) : ℤ) = (a + 1) * (b + 1) - 1 by
        push_cast; ring] at h3
    have h4 : ((-1 : R) ^ a) * (-1) ^ a = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    push_cast at h1 ⊢
    rw [h2]
    linear_combination -(x ^ (a + 1) + y ^ (a + 1)) * h1 - h0 - (-1) ^ (a * (b + 1)) * h3 +
      (-1) ^ (a * b) * (Chebyshev.S R ((a + 1) * (b + 1) - 1)).eval (-x - y) * h4

/-- **The coloured value of the Hopf link is symmetric in the two colours.** -/
theorem unknotValue_mul_ringValue_comm (A : Rˣ) (a b : ℕ) :
    unknotValue A a * ringValue A a b = unknotValue A b * ringValue A b a := by
  have h : ((A ^ 2 : Rˣ) : R) * ((A ^ 2)⁻¹ : Rˣ) = 1 := Units.mul_inv _
  have h1 : ∀ a b : ℕ, ringValue A a b = (Chebyshev.S R b).eval
      (-(((A ^ 2 : Rˣ) : R) ^ (a + 1) + (((A ^ 2)⁻¹ : Rˣ) : R) ^ (a + 1))) := fun a b => by
    simp only [ringValue, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul, mul_add, mul_one]
  rw [h1, h1, unknotValue, unknotValue, eval_S_mul_eval_S h, eval_S_mul_eval_S h, mul_comm a b,
    mul_comm ((a : ℤ) + 1)]

end FurtherNotions.PlumbingWRT
