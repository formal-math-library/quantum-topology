import Canon.Lemmas.Jacobi.Universality.ChordBounds
import Canon.Published3.Knot.GaussLinkingIntegral

/-!
# The density of a chord of a curve

The density of the chord between two points of a curve is the integrand of the linking integral of
Gauss for the curve with itself, divided by the area of the unit sphere.
-/

open Jacobi

namespace Published3.Links.ChordDensity

/-- The density of a chord is the official integrand of the linking integral for a curve with
itself, divided by `4π`. -/
theorem chordDensity_eq_gaussLinkingDensity (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (u v : ℝ) :
    Universality.chordDensity γ u v = gaussLinkingDensity γ γ v u / (4 * Real.pi) := by
  rw [Universality.chordDensity_eq, gaussLinkingDensity, Matrix.det_fin_three, div_div,
    mul_comm (‖_‖ ^ 3)]
  congr 1
  simp [Convergence.tripleDet]
  ring

end Published3.Links.ChordDensity
