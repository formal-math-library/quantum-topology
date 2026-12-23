/-
The A-polynomial of the figure-eight knot in the 3-sphere.
-/
import Canon.APolynomial
import Canon.Knot.FigureEight
import Canon.Lemmas.APolynomial.FigureEight
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Knot.FigureEightPeripheral
import Canon.Lemmas.Knot.Sphere

/-!
# The A-polynomial of the figure-eight knot

The figure-eight knot of `ℝ³`, seen in the 3-sphere, has the A-polynomial
`(l - 1) (m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴)`.  The knot is isotopic to a closed braid of
the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, whose group has the Artin presentation treated in
`Canon.Lemmas.APolynomial.FigureEight`, and isotopic knots have the same A-polynomials.
-/

open MvPolynomial

open scoped Manifold

namespace Knot

/-- The figure-eight knot in the 3-sphere has the A-polynomial
`(X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 - (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4)`,
where `X 0` is the eigenvalue of the longitude and `X 1` that of the meridian. -/
theorem isAPolynomial_figureEight_toSphere :
    IsAPolynomial figureEight.toSphere ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4)) := by
  obtain ⟨w, L', hw, hL', hiso⟩ := Braid.ClosedBraid.isClosure_figureEight
  obtain ⟨L, hL, hiso'⟩ := hL'.exists_isotopic_of_mk_eq (w' := Braid.figureEightWord)
    (hw.trans Braid.ClosedBraid.mk_figureEightWord.symm)
  obtain ⟨x, μ, ℓ, Θ, hp, hμ, hℓ⟩ := hL.exists_isPeripheralPair_figureEight
  exact (hiso'.symm.trans hiso).toSphere.isAPolynomial_iff.1 ⟨x, μ, ℓ, hp,
    (_root_.IsAPolynomial.mulEquiv_iff Θ).1
      (APolynomial.isAPolynomial_figureEight_artin (Θ μ) (Θ ℓ) hμ hℓ)⟩

end Knot
