/-
The integrand of the Gauss integral of the proofs is the official one.
-/
import Canon.Other.Proofs.Lemmas.Knot.GaussIntegral
import Canon.Published3.Knot.GaussLinkingIntegral

/-!
# The integrand of the linking integral of Gauss

The proofs use the integrand of the linking integral with the rows of the determinant in another
order: the tangent vectors first and then the chord.

## Main results

* `Published3.Links.density_eq_gaussLinkingDensity`
-/

namespace Published3.Links

/-- **The integrand of the linking integral of Gauss** of the proofs is the official one. -/
theorem density_eq_gaussLinkingDensity (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    Canon.GaussIntegral.density γ δ s t = gaussLinkingDensity γ δ s t := by
  rw [Canon.GaussIntegral.density, gaussLinkingDensity]
  congr 1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  ring

end Published3.Links
