/-
Rules for the reduced coloured Jones polynomials: the round circle, non-vanishing, degrees.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.LinkPoly.ColoredJonesLoop

/-!
# The reduced coloured Jones polynomials: degrees

The reduced coloured Jones polynomial `LinkPoly.coloredJonesRatio D o n` is the quotient of the
coloured Jones polynomial of `D` by that of the round circle, whose highest and lowest powers of
`q = A ^ (-4)` are `(n - 1) / 2` and `-(n - 1) / 2`.  So the degrees of the reduced polynomial are
those of the coloured Jones polynomial shifted by `(n - 1) / 2`.

## Main results

* `LinkPoly.coloredJones_roundCircle`: the value of the round circle.
* `LinkPoly.coloredJonesRatio_ne_zero_iff`, `LinkPoly.maxQDegree_coloredJonesRatio`,
  `LinkPoly.minQDegree_coloredJonesRatio`: non-vanishing and degrees of the reduced polynomial
  in terms of the coloured Jones polynomial.
* `LinkPoly.qDegree_coloredJonesRatio_of_extremes`: the same from the least and the greatest
  exponent of `A` in the coloured Jones polynomial.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The `n`-th coloured Jones polynomial of the round circle, with any orientation, is
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))`. -/
theorem coloredJones_roundCircle (o : roundCircle.Orientation) (n : ℕ) :
    coloredJones roundCircle o n = ∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ)) := by
  rw [coloredJones_of_numCrossings_eq_zero roundCircle o rfl n]
  exact pow_one _

/-- The reduced coloured Jones polynomial with the quotient written out. -/
theorem coloredJonesRatio_eq_div (D : PD) (o : D.Orientation) (n : ℕ) :
    coloredJonesRatio D o n = toRatFunc (coloredJones D o n) /
      toRatFunc (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) := by
  rw [coloredJonesRatio, coloredJones_roundCircle]

/-- The reduced coloured Jones polynomial does not depend on the orientation chosen on the round
circle. -/
theorem coloredJonesRatio_eq_div_roundCircle (D : PD) (o : D.Orientation)
    (o' : roundCircle.Orientation) (n : ℕ) :
    coloredJonesRatio D o n =
      toRatFunc (coloredJones D o n) / toRatFunc (coloredJones roundCircle o' n) := by
  rw [coloredJonesRatio_eq_div, coloredJones_roundCircle]

/-- The reduced coloured Jones polynomial of the round circle is `1` for every colour `n ≥ 1`. -/
theorem coloredJonesRatio_roundCircle (o : roundCircle.Orientation) {n : ℕ} (hn : 1 ≤ n) :
    coloredJonesRatio roundCircle o n = 1 := by
  rw [coloredJonesRatio_eq_div, coloredJones_roundCircle]
  exact div_self (qDegree_toRatFunc_sum_range_T n hn).1

/-- The colour `0` gives the value `0`. -/
theorem coloredJonesRatio_zero (D : PD) (o : D.Orientation) : coloredJonesRatio D o 0 = 0 := by
  rw [coloredJonesRatio_eq_div]
  simp

/-- For a colour `n ≥ 1` the reduced coloured Jones polynomial vanishes exactly when the coloured
Jones polynomial does. -/
theorem coloredJonesRatio_ne_zero_iff (D : PD) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n) :
    coloredJonesRatio D o n ≠ 0 ↔ coloredJones D o n ≠ 0 := by
  rw [coloredJonesRatio_eq_div]
  constructor
  · intro h h0
    apply h
    rw [h0, map_zero, zero_div]
  · intro h
    exact div_ne_zero (toRatFunc_ne_zero h) (qDegree_toRatFunc_sum_range_T n hn).1

/-- For a colour `n ≥ 1` and a nonzero coloured Jones polynomial, the highest power of `q` in the
reduced polynomial is that of the coloured Jones polynomial minus `(n - 1) / 2`. -/
theorem maxQDegree_coloredJonesRatio (D : PD) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n)
    (h : coloredJones D o n ≠ 0) :
    maxQDegree (coloredJonesRatio D o n) =
      maxQDegree (toRatFunc (coloredJones D o n)) - ((n : ℚ) - 1) / 2 := by
  obtain ⟨h0, h1, -⟩ := qDegree_toRatFunc_sum_range_T n hn
  rw [coloredJonesRatio_eq_div, maxQDegree_div (toRatFunc_ne_zero h) h0, h1]

/-- For a colour `n ≥ 1` and a nonzero coloured Jones polynomial, the lowest power of `q` in the
reduced polynomial is that of the coloured Jones polynomial plus `(n - 1) / 2`. -/
theorem minQDegree_coloredJonesRatio (D : PD) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n)
    (h : coloredJones D o n ≠ 0) :
    minQDegree (coloredJonesRatio D o n) =
      minQDegree (toRatFunc (coloredJones D o n)) + ((n : ℚ) - 1) / 2 := by
  obtain ⟨h0, -, h2⟩ := qDegree_toRatFunc_sum_range_T n hn
  rw [coloredJonesRatio_eq_div, minQDegree_div (toRatFunc_ne_zero h) h0, h2]
  ring

/-- If the coloured Jones polynomial of colour `n ≥ 1` has least exponent `a` and greatest
exponent `b` in the variable `A`, then the reduced polynomial is not zero, its highest power of
`q = A ^ (-4)` is `-a / 4 - (n - 1) / 2` and its lowest power of `q` is `-b / 4 + (n - 1) / 2`. -/
theorem qDegree_coloredJonesRatio_of_extremes (D : PD) (o : D.Orientation) {n : ℕ} (hn : 1 ≤ n)
    {a b : ℤ} (h : StateSum.Extremes (coloredJones D o n) a b) :
    coloredJonesRatio D o n ≠ 0 ∧
      maxQDegree (coloredJonesRatio D o n) = -(a : ℚ) / 4 - ((n : ℚ) - 1) / 2 ∧
      minQDegree (coloredJonesRatio D o n) = -(b : ℚ) / 4 + ((n : ℚ) - 1) / 2 := by
  have hne : coloredJones D o n ≠ 0 := by
    intro h0
    apply h.1
    rw [h0]
    simp
  obtain ⟨-, h1, h2⟩ := qDegree_toRatFunc h
  exact ⟨(coloredJonesRatio_ne_zero_iff D o hn).2 hne,
    by rw [maxQDegree_coloredJonesRatio D o hn hne, h1],
    by rw [minQDegree_coloredJonesRatio D o hn hne, h2]⟩

end LinkPoly
