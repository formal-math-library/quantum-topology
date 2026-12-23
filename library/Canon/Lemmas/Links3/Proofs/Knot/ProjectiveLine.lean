/-
The projective line in the space of unit quaternions modulo signs.
-/
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Published3.Knot.ProjectiveLine

/-!
# The projective line in the space of unit quaternions modulo signs

The proofs take real projective three-space as the quotient of the unit quaternions by `{1, -1}`,
and the projective line `Knot.projectiveLine` in it.  The map `(z, w) ↦ z + w j` of the unit sphere
of `ℂ²` onto the unit quaternions makes this quotient the lens space `L(2, 1)`, and the official
projective line for this projection is the same knot, with the same parameter.

## Main results

* `Published3.Links.ProjectiveLine.isLensSpaceProjection_quaternionCover`: the projection.
* `Published3.Links.ProjectiveLine.projectiveLine_quaternionCover`: the knots are equal.
-/

noncomputable section

open Metric Manifold3 Quaternion
open scoped Quaternion Manifold ContDiff

namespace Published3.Links.ProjectiveLine

attribute [local instance] fact_finrank_eq_three_add_one fact_finrank_euclideanSpace_four
  finrank_real_complexPlane_eq_three_add_one

/-- The projection of the unit sphere of `ℂ²` onto the unit quaternions modulo signs. -/
def quaternionCover (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : SphereQuotient signSubgroup :=
  projectiveCover (coordSphere x)

/-- The unit quaternions modulo signs are the lens space `L(2, 1)`. -/
theorem isLensSpaceProjection_quaternionCover :
    IsLensSpaceProjection (𝓡 3) 2 1 quaternionCover := by
  refine ⟨fun x => ?_, projectiveCover_surjective.comp coordSphere.surjective, fun x y => ?_⟩
  · have h := (unitSphereDiffeomorph.symm.isLocalDiffeomorph (coordSphere x)).comp (𝓡 3)
      (SphereQuotient signSubgroup)
      ((SphereQuotient.isLocalDiffeomorph_mk signSubgroup).of_le le_top _)
    exact (coordSphere.isLocalDiffeomorph x).comp (𝓡 3) (SphereQuotient signSubgroup) h
  · rw [LensSpace.mk_eq_mk_iff, ComplexSphere.exists_zpow_iff_eq_or_eq_neg
      Circle.coe_exp_two_pi_div_two odd_one]
    refine projectiveCover_eq_iff.trans (or_congr coordSphere.injective.eq_iff ?_)
    have h : coordSphere (-x) = -coordSphere x := Subtype.ext (map_neg coordIsometry _)
    exact h ▸ coordSphere.injective.eq_iff

/-- **The projective lines agree**: for the projection of the unit sphere of `ℂ²` onto the unit
quaternions modulo signs, the official projective line is that of the proofs. -/
theorem projectiveLine_quaternionCover :
    Published3.projectiveLine isLensSpaceProjection_quaternionCover = Knot.projectiveLine := by
  refine Knot.Link.ext fun i t => ?_
  refine congrArg (SphereQuotient.mk signSubgroup) (unitSphereHomeomorph.injective ?_)
  rw [Homeomorph.apply_symm_apply]
  refine Subtype.ext (PiLp.ext fun j => ?_)
  rw [coe_coordSphere, coe_unitSphereHomeomorph]
  fin_cases j <;> simp [greatCirclePoint, -Complex.ofReal_div]

end Published3.Links.ProjectiveLine
