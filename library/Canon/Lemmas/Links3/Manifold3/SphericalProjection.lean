/-
Examples of projections of the unit quaternions onto spherical space forms.
-/
import Canon.Published3.Manifold3.SphericalProjection
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.ProjectiveSpace

/-!
# Examples of projections onto spherical space forms

* `Published3.SphericalSpaceForm.IsProjection.mk_orbit`: the orbit projection of a finite group.
* `Published3.SphericalSpaceForm.IsProjection.refl`: the identity of the sphere.
-/

open Manifold3
open scoped Manifold ContDiff Quaternion

namespace Published3.SphericalSpaceForm.IsProjection

attribute [local instance] Manifold.finrank_real_quaternion_fact

/-- The orbit projection of a finite group of unit quaternions presents its orbit space as a
spherical space form. -/
theorem mk_orbit (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    IsProjection G (SphereQuotient.mk G) where
  isLocalDiffeomorph := IsLocalDiffeomorph.of_le (SphereQuotient.isLocalDiffeomorph_mk G) le_top
  surjective := SphereQuotient.mk_surjective G
  eq_iff _ _ := SphereQuotient.mk_eq_mk_iff G

/-- The identity of the sphere is the projection for the trivial group. -/
theorem refl : IsProjection ⊥ (id : Metric.sphere (0 : ℍ[ℝ]) 1 → Metric.sphere (0 : ℍ[ℝ]) 1) where
  isLocalDiffeomorph := (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph
  surjective := Function.surjective_id
  eq_iff x y := by simp [eq_comm]

end Published3.SphericalSpaceForm.IsProjection
