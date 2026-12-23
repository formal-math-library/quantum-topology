/-
The reduced coloured Jones polynomials in terms of the decorated bracket.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.LinkPoly.ColoredJonesRatio

/-!
# The reduced coloured Jones polynomials and the decorated bracket

## Main result

* `FurtherTheorems.JonesTail.coloredJonesRatio_succ`: the library's reduced coloured Jones polynomial
  is a sign and a factor for the writhe times the decorated bracket, divided by that of the circle.
-/

open LinkPoly
open scoped LaurentPolynomial

namespace FurtherTheorems.JonesTail

/-- The coloured Jones polynomial in terms of the decorated bracket. -/
theorem toRatFunc_coloredJones_succ (D : Diagram.PD) (o : D.Orientation) (n : ℕ) :
    toRatFunc (coloredJones D o (n + 1)) = (-1) ^ (n * Fintype.card D.Component) *
      (((-1) ^ n * RatFunc.X ^ ((n + 1) ^ 2 - 1)) ^ (-D.writhe o) *
        toRatFunc (decoratedBracket D n)) := by
  have hA : (Units.map (toRatFunc : ℤ[T;T⁻¹] →* RatFunc ℚ)
      (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : RatFunc ℚ) = RatFunc.X := by
    change toRatFunc (LaurentPolynomial.T 1) = _
    rw [toRatFunc_T, zpow_one]
  have h : toRatFunc (coloredJones D o (n + 1)) = _ :=
    map_coloredJonesAt toRatFunc (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit D o (n + 1)
  have h' : toRatFunc (decoratedBracket D n) = _ :=
    map_multiBracketAt toRatFunc (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit D _
  rw [h, h', coloredJonesAt_eq_multiBracketAt, Nat.add_sub_cancel,
    show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, Units.val_zpow_eq_zpow_val, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hA, Units.val_neg,
    Units.val_one, zpow_neg, ← inv_zpow, mul_inv, ← inv_pow, ← inv_pow, inv_neg_one]
  simp only [Polynomial.Chebyshev.map_S]
  ring

/-- **The reduced coloured Jones polynomial** in terms of the decorated bracket. -/
theorem coloredJonesRatio_succ (D : Diagram.PD) (o : D.Orientation) (n : ℕ) :
    coloredJonesRatio D o (n + 1) = (-1) ^ (n * (Fintype.card D.Component + 1)) *
      (((-1) ^ n * RatFunc.X ^ ((n + 1) ^ 2 - 1)) ^ (-D.writhe o) *
        toRatFunc (decoratedBracket D n) / toRatFunc (decoratedBracket roundCircle n)) := by
  have hs : (-1 : RatFunc ℚ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hw : roundCircle.writhe roundCircleOrientation = 0 := by
    decide
  have hc : Fintype.card roundCircle.Component = 1 := by
    decide
  rw [coloredJonesRatio, toRatFunc_coloredJones_succ, toRatFunc_coloredJones_succ, hw, hc, neg_zero,
    zpow_zero, one_mul, mul_one, mul_div_mul_comm, mul_add, mul_one, pow_add]
  congr 1
  rw [div_eq_iff (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), mul_assoc, hs, mul_one]

end FurtherTheorems.JonesTail
