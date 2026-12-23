/-
The closed formula for a right triangle is the volume of a right-angled simplex.
-/
import Canon.Lemmas.Hyperbolic.RadialPolygon
import Canon.Lemmas.Links2.Hyperbolic.RightAngledSimplex

/-!
# The closed formula for a right triangle

`Hyperbolic.rightTriangleTerm d φ` is a combination of three values of the Lobachevsky function.  It
is the hyperbolic volume of the official simplex `Published2.Hyperbolic.rightAngledSimplex φ d`,
which lies over a right triangle with the angle `φ`, and it changes its sign with `φ`.

## Main results

* `Published3.Links.RightTriangle.rightTriangleTerm_eq_measure`: the term is the volume.
* `Published3.Links.RightTriangle.rightTriangleTerm_eq_sign_mul`: the same for angles of both signs.
-/

open MeasureTheory Real Hyperbolic
open Published2.Hyperbolic (rightAngledSimplex)

namespace Published3.Links.RightTriangle

/-- **The closed formula for a right triangle** is the volume of the official simplex. -/
theorem rightTriangleTerm_eq_measure {d φ : ℝ} (h0 : 0 < φ) (h1 : φ ≤ d) (h2 : d < π / 2) :
    rightTriangleTerm d φ = (volume (rightAngledSimplex φ d)).toReal := by
  rw [Published2.Hyperbolic.volume_rightAngledSimplex h0 h1 h2, ENNReal.toReal_ofReal
    (Published2.Hyperbolic.lobachevsky_combination_nonneg h0 h1 h2), rightTriangleTerm, add_comm φ,
    ← neg_sub d φ, lobachevsky_neg]
  ring

/-- For an angle `φ` of any sign, the closed formula is the volume of the official simplex with the
angle `|φ|`, with the sign of `φ`. -/
theorem rightTriangleTerm_eq_sign_mul {d φ : ℝ} (h1 : |φ| ≤ d) (h2 : d < π / 2) :
    rightTriangleTerm d φ = SignType.sign φ * (volume (rightAngledSimplex |φ| d)).toReal := by
  rcases lt_trichotomy φ 0 with h | rfl | h
  · rw [abs_of_neg h] at h1 ⊢
    rw [← rightTriangleTerm_eq_measure (neg_pos.2 h) h1 h2, rightTriangleTerm_neg, sign_neg h]
    simp
  · simp [rightTriangleTerm_zero]
  · rw [abs_of_pos h] at h1 ⊢
    rw [← rightTriangleTerm_eq_measure h h1 h2, sign_pos h]
    simp

end Published3.Links.RightTriangle
