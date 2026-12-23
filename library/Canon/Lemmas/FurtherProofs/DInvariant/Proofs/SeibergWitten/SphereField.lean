import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Manifold.DifferentialForm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The field of spherical coordinates on flat space

The file starts with the values on two vectors of a combination of wedge products of real
one-forms on a normed space, `FurtherProofs.DInvariant.Manifold.smul_sum_smul_wedgeOneAt_apply`.

For the direction `n` of a vector field on a three-manifold with a frame, the two-form
`∑ l, n l • (d (n (l + 1)) ∧ d (n (l + 2)))`, the pull-back by `n` of the area form of the unit
sphere, is minus the curvature of the base gauge field divided by `i`
(`FurtherProofs.DInvariant.SeibergWitten.smul_sum_direction_smul_wedgeOneAt_apply_frame`).

On `Fin 3 → ℝ` with the coordinate frame, the vector field
`FurtherProofs.DInvariant.SeibergWitten.sphereField` has at the point `y` the value `(cos (y 1) *
sin (y 0), sin (y 1) * sin (y 0), cos (y 0))`: the point of the unit sphere with polar angle `y 0`
and azimuth `y 1`. It is a field of unit vectors, so it is its own direction, and its direction is
not constant. The file computes the direction and the differentials of its three components; they
serve as an example for two-forms which are pull-backs of forms on the sphere by the direction of a
field.

For the spin-c structure of this field the curvature of the base gauge field on the first two
coordinate fields is `-sin (y 0)`
(`FurtherProofs.DInvariant.SeibergWitten.curvature_sphereField_zero_one`), a function which is not
square integrable on the space of triples
(`FurtherProofs.DInvariant.SeibergWitten.not_memLp_sin_apply_zero`): no gauge field of class
`L²_1` cancels a square integrable perturbation
(`FurtherProofs.DInvariant.SeibergWitten.not_exists_curvature_add_sphereField`). -/

open scoped Manifold ContDiff

open Set Manifold

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The wedge product of two real one-forms `a` and `b` on a normed space, on the vectors `v` and
`w`, is `a v * b w - a w * b v`. -/
theorem wedgeOneAt_mul_ofSubsingleton_apply (a b : E →L[ℝ] ℝ) (v w : E) :
    wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) a)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) b) ![v, w] =
      a v * b w - a w * b v := by
  unfold wedgeOneAt
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one]
  simp

/-- The value on the vectors `v` and `w` of the two-form `c • ∑ i, n i • (A i ∧ B i)`, for real
one-forms `A i` and `B i` on a normed space. -/
theorem smul_sum_smul_wedgeOneAt_apply {ι : Type*} [Fintype ι] (c : ℝ) (n : ι → ℝ)
    (A B : ι → E →L[ℝ] ℝ) (v w : E) :
    (c • ∑ i, n i • wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (A i))
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (B i))) ![v, w] =
      c * ∑ i, n i * (A i v * B i w - A i w * B i v) := by
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeOneAt_mul_ofSubsingleton_apply]

end FurtherProofs.DInvariant.Manifold
