import Canon.Lemmas.JonesCounting.FourthRootValue
import Mathlib.Analysis.Complex.Norm

/-!
# The Jones polynomial at `t = -1` from the word of a diagram

`JonesCounting.fourthRootPair` reads two natural numbers from the word of an oriented link diagram.
Their difference is the integral factor of the official Jones polynomial `LinkPoly.jones` at
`t = -1`, which is an integer times a power of `t ^ (1 / 2)`. Up to sign it is the absolute value of
the Jones polynomial there.
-/

open Diagram JonesCounting LinkPoly

namespace Published2.Links.Diagram

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool} {s : ℂˣ}

/-- **The integral factor at `t = -1`.** For every word of an oriented link diagram and each value
`s` of `t ^ (1 / 2)` with `s ^ 2 = -1`, the Jones polynomial is `m s ^ a` for the exponent `a` read
from the word exactly when `m` is the difference of the two numbers read from it. -/
theorem eval₂_jones_eq_mul_pow_iff (h : IsRecordOf D o p) (hs : (s : ℂ) ^ 2 = -1) (m : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s (jones D o) = m * (s : ℂ) ^ fourthRootExp p ↔
      ((fourthRootPair p).1 : ℤ) - (fourthRootPair p).2 = m := by
  rw [h.eval₂_jones_of_sq_eq_neg_one s hs, mul_left_inj' (pow_ne_zero _ s.ne_zero), Int.cast_inj]

/-- Up to sign this difference is the absolute value of the Jones polynomial at `t = -1`. -/
theorem abs_fourthRootPair_eq (h : IsRecordOf D o p) (hs : (s : ℂ) ^ 2 = -1) :
    ((|((fourthRootPair p).1 : ℤ) - (fourthRootPair p).2| : ℤ) : ℝ) =
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s (jones D o)‖ := by
  have h1 : ‖(s : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [← norm_pow, hs, norm_neg, norm_one]
  rw [(eval₂_jones_eq_mul_pow_iff h hs _).2 rfl, norm_mul, norm_pow, h1, one_pow, mul_one,
    Complex.norm_intCast, Int.cast_abs]

end Published2.Links.Diagram
