/-
The closed surface of genus zero and the Riemann sphere.
-/
import Canon.Lemmas.RiemannSurface.SphereGenus
import Canon.Published2.PolygonSurface.Sphere

/-!
# The closed surface of genus zero and the Riemann sphere

The proofs identify the polygon surface of genus zero, a disc with its circle collapsed to a point,
with the sphere `ℂ ∪ {∞}`.  Their homeomorphism is the official one.

## Main results

* `Published2.Links.RiemannSphere.surfaceZeroHomeomorph_eq`: the homeomorphisms are equal.
-/

open Canon.Models.RiemannSphereOnePoint OnePoint

namespace Published2.Links.RiemannSphere

/-- The homeomorphism of the proofs from the closed surface of genus zero to the sphere is the
official one. -/
theorem surfaceZeroHomeomorph_eq : surfaceZeroHomeomorph = PolygonSurface.sphereHomeomorph := by
  refine Homeomorph.ext fun p => ?_
  obtain ⟨q, rfl⟩ := PolygonSurface.sphereHomeomorph.symm.surjective p
  refine Eq.trans ?_ (PolygonSurface.sphereHomeomorph.apply_symm_apply q).symm
  induction q using OnePoint.rec with
  | infty =>
    change discToSphere 1 = ∞
    simp [discToSphere]
  | coe z =>
    change discToSphere (Homeomorph.unitBall z) = z
    have h := mem_ball_zero_iff.1 (Homeomorph.unitBall z).2
    rw [discToSphere, if_pos h]
    exact congrArg _ (OpenPartialHomeomorph.univUnitBall.left_inv (Set.mem_univ z))

end Published2.Links.RiemannSphere
