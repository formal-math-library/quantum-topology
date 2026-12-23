import Canon.Lemmas.Bordism.GluckCriterion.ProjectivePlaneTubes
import Canon.Published3.LinearAlgebra.AffineChart

/-!
# The affine charts of the complex projective plane

The partial diffeomorphism `Kirby.ProjectivePlane.chartDiffeo` from the four-dimensional Euclidean
space to the complex projective plane is the inverse of the official affine chart, when the two
complex coordinates are read as four real ones.

## Main definition and result

* `coordinates`: the four real coordinates of a pair of complex numbers.
* `chartDiffeo_symm_eq`: the two charts agree.
-/

open Kirby

noncomputable section

namespace Published3.Links.AffineChart

/-- The real and imaginary parts of two complex numbers, as a point of Euclidean space. -/
def coordinates : (Fin 2 → ℂ) ≃ EuclideanSpace ℝ (Fin 4) :=
  (finTwoArrowEquiv ℂ).trans toR4.toEquiv

/-- **The affine charts are the same.** In every point, outside the domain of the chart too, the
inverse of `chartDiffeo i` has the official affine coordinates. -/
theorem chartDiffeo_symm_eq (i : Fin 3) :
    (ProjectivePlane.chartDiffeo i).toPartialEquiv.symm =
      (affineChart i).toPartialEquiv.transEquiv coordinates := by
  have h (p : ProjectivePlane) (k : Fin 3) :
      ProjectivePlane.coord i k p = (p.rep i)⁻¹ * p.rep k := by
    have hp : ProjectivePlane.mk ⟨p.rep, p.rep_nonzero⟩ = p := p.mk_rep
    conv_lhs => rw [← hp]
    rw [ProjectivePlane.coord_mk, div_eq_inv_mul]
  refine PartialEquiv.ext (fun p => ?_) (fun x => ?_) (Set.ext fun p => ?_)
  · exact congrArg toR4 (Prod.ext (h p _) (h p _))
  · rfl
  · change ProjectivePlane.coord i i p ≠ 0 ↔ p.rep i ≠ 0
    rw [h]
    simp

end Published3.Links.AffineChart
