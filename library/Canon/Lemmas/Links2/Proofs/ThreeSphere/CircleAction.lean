/-
The weighted rotations of the three-sphere that the proofs use are the official circle actions.
-/
import Canon.Lemmas.Manifold3.ProjectiveSplitting
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration
import Canon.Published2.ThreeSphere.CircleAction

/-!
# Circle actions on the three-sphere

The proofs turn the two complex coordinates of the unit sphere of `ℝ⁴`.  Under the homeomorphism
with the unit sphere of `ℂ²` this is the official circle action with the same weights.

## Main results

* `Published2.Links.ThreeSphere.complexSphereHomeomorph_circleAction`
-/

namespace Published2.Links.ThreeSphere

/-- The homeomorphism of the unit spheres of `ℂ²` and `ℝ⁴` carries the official circle action with
weights `q` and `p` to the rotation of the proofs with parameters `p` and `q`, for all integers `p`
and natural numbers `q`. -/
theorem complexSphereHomeomorph_circleAction (p : ℤ) (q : ℕ) (u : Circle)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Manifold3.complexSphereHomeomorph (Published2.ThreeSphere.circleAction q p u z) =
      Canon.SphereThree.weightedRotation p q u (Manifold3.complexSphereHomeomorph z) := by
  have h0 : (Published2.ThreeSphere.circleAction q p u z).1 0 = (u ^ q : Circle) * z.1 0 :=
    congrArg (fun a : Circle => (a : ℂ) * z.1 0) (zpow_natCast u q)
  have h1 : (Published2.ThreeSphere.circleAction q p u z).1 1 = (u ^ p : Circle) * z.1 1 := rfl
  refine Canon.SphereThree.ext_coord ?_ ?_
  · rw [Canon.SphereThree.weightedRotation, Canon.SphereThree.firstCoord_ofCoords]
    exact h0
  · rw [Canon.SphereThree.weightedRotation, Canon.SphereThree.secondCoord_ofCoords]
    exact h1

end Published2.Links.ThreeSphere
