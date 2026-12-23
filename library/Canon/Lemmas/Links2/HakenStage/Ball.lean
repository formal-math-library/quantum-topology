/-
The boundary of the closed ball of dimension three.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Incompressible

/-!
# The boundary of the closed ball

The boundary of the closed ball of dimension three is the 2-sphere.  It is simply connected.
-/

open Metric Set

namespace Published2.HakenStage

/-- The boundary of the closed ball of dimension three is the 2-sphere. -/
noncomputable def boundaryClosedBallHomeomorph :
    TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (Homeomorph.setCongr TopManifold.boundary_closedBall).trans
    { toFun := fun z => ⟨z.1.1, mem_sphere_zero_iff_norm.2 z.2⟩
      invFun := fun z => ⟨⟨z.1, sphere_subset_closedBall z.2⟩, mem_sphere_zero_iff_norm.1 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The boundary of the closed ball of dimension three is simply connected. -/
theorem simplyConnectedSpace_boundary_closedBall :
    SimplyConnectedSpace ↥(TopManifold.boundary 3
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  boundaryClosedBallHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The boundary of the closed ball of dimension three is injective on fundamental groups. -/
theorem isPi1Injective_boundary_closedBall : Manifold3.IsPi1Injective
    (TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := fun x => by
  have := simplyConnectedSpace_boundary_closedBall
  have : Subsingleton (FundamentalGroup ↥(TopManifold.boundary 3
    (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) x) := inferInstance
  exact Function.injective_of_subsingleton _

end Published2.HakenStage
