/-
The coloured Jones polynomial of colour 2 of the left-handed trefoil.
-/
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.StateTable
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.MultiBracket

/-!
# The coloured Jones polynomial of colour `2` of the left-handed trefoil

## Main result

* `FurtherTheorems.JonesTail.coloredJonesRatio_trefoilCode`: it is `A ^ 4 + A ^ 12 - A ^ 16`.
-/

open Diagram Diagram.StateTable LaurentPolynomial LinkPoly

namespace FurtherTheorems.JonesTail

set_option maxRecDepth 100000 in
/-- The bracket of the diagram of the left-handed trefoil. -/
theorem bracket_trefoilCode :
    bracketAt (isUnit_T (R := ℤ) 1).unit ((Example.trefoilCode true).cable fun _ => 1) =
      (-T 2 - T (-2)) * (T 7 - T 3 - T (-5)) := by
  have hl : ((Example.trefoilCode true).cable fun _ => 1).bracketCoeffs =
      [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0] := by
    decide +kernel
  refine (PD.sum_bracket_laurent _ (by decide +kernel) (m := -15) (by decide +kernel) hl).trans ?_
  simp only [laurentOfList, mul_sub, sub_mul, neg_mul, ← T_add]
  norm_num
  ring

/-- The coloured Jones polynomial of colour `2` of the left-handed trefoil, with the value of the
circle as a factor. -/
theorem coloredJones_trefoilCode :
    coloredJones (Example.trefoilCode true) (Example.trefoilCodeOrientation true) 2 =
      (T 4 + T 12 - T 16) * (T 2 + T (-2)) := by
  have hS : Polynomial.Chebyshev.S ℤ[T;T⁻¹] (((2 : ℕ) : ℤ) - 1) = Polynomial.X := by norm_num
  have hb := multiBracketAt_monomial (isUnit_T (R := ℤ) 1).unit (Example.trefoilCode true)
    fun _ => 1
  simp only [pow_one] at hb
  have h1 : (2 - 1 : ℕ) = 1 := rfl
  have h2 : (2 ^ 2 - 1 : ℕ) = 3 := rfl
  have hw : (Example.trefoilCode true).writhe (Example.trefoilCodeOrientation true) =
      -((3 : ℕ) : ℤ) := Example.writhe_trefoilCode.1
  have hc : Fintype.card (Example.trefoilCode true).Component = 1 := by decide
  rw [coloredJones_eq_multiBracket, multiBracket, hS, hb, bracket_trefoilCode, hw, hc, h1, h2,
    zpow_neg, zpow_natCast, ← inv_pow, mul_inv, ← inv_pow, ← inv_pow, inv_inv, inv_neg, inv_one,
    Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, Units.val_neg, Units.val_one, T_pow]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, Nat.cast_ofNat]
  abel

/-- **The coloured Jones polynomial of colour `2`** of the left-handed trefoil. -/
theorem coloredJonesRatio_trefoilCode :
    coloredJonesRatio (Example.trefoilCode true) (Example.trefoilCodeOrientation true) 2 =
      RatFunc.X ^ 4 + RatFunc.X ^ 12 - RatFunc.X ^ 16 := by
  have hs : (∑ k ∈ Finset.range 2, T (2 * (((2 : ℕ) : ℤ) - 1) - 4 * (k : ℤ)) : ℤ[T;T⁻¹]) =
      T 2 + T (-2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have h0 : toRatFunc (T 2 + T (-2)) ≠ 0 := by
    rw [← hs]
    exact (qDegree_toRatFunc_sum_range_T 2 one_le_two).1
  rw [coloredJonesRatio_eq_div, coloredJones_trefoilCode, hs, map_mul, mul_div_assoc, div_self h0,
    mul_one, map_sub, map_add, toRatFunc_T, toRatFunc_T, toRatFunc_T]
  norm_cast

end FurtherTheorems.JonesTail
