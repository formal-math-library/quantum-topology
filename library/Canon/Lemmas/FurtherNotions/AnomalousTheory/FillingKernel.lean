/-
The Lagrangian subspace of a filled surface in homology.
-/
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.FurtherNotions.AnomalousTheory

/-!
# The classes that bound in a filling

A filled surface gives a surface with a Lagrangian subspace of its first cohomology.  In terms of
homology this is the kernel of the map from the surface to its filling.

## Main result

* `FurtherNotions.FilledSurface.lagrangian_decorated_eq_comap_ker`: Poincaré duality takes exactly the
  classes of the Lagrangian subspace to classes that bound in the filling.
-/

open AlgebraicTopology Bundle BordismB Checks HigherBord

universe w

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- **The Lagrangian subspace of a filled surface** consists of the classes whose Poincaré duals lie
in the kernel of the map from the first homology of the surface to that of the filling. -/
theorem FilledSurface.lagrangian_decorated_eq_comap_ker (C : Type w) (N : FilledSurface hφ)
    {D : singularCohomologyB ℝ N.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne N.surface.carrier}
    (hD : IsDuality N.surface D) : (N.decorated C).lagrangian =
      (LinearMap.ker (HomologyOne.map N.filling.outEnd)).comap D.toLinearMap := by
  rw [← map_pushLagrangian_bot N.filling hD]
  exact (Submodule.comap_map_eq_of_injective D.injective _).symm

end FurtherNotions
