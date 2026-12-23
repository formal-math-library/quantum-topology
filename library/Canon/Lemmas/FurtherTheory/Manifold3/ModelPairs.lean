/-
Surfaces in the boundary of the thickened one-holed torus, of the cylinder and of the solid torus.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.PinchedTorusPair

/-!
# Model pairs

The thickened one-holed torus, the cylinder and the solid torus are compact orientable irreducible
3-manifolds.  So together with a closed surface in the boundary that is injective on fundamental
groups they satisfy all the conditions on an incompressible pair, which are spelled out here.

## Main results

* `FurtherTheory.holedTorus_pair`, `FurtherTheory.holedTorus_ends`.
* `FurtherTheory.cylinder_pair`.
* `FurtherTheory.solidTorus_pair`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples

namespace FurtherTheory

/-- The thickened one-holed torus with a surface in its boundary. -/
theorem holedTorus_pair {P : Set TorusBlock} (h1 : IsClosed P) (h2 : P ⊆ boundary 3 TorusBlock)
    (h3 : IsTopologicalManifold 2 ↥P) (h4 : IsPi1Injective P) :
    IsTopologicalManifold 3 TorusBlock ∧ CompactSpace TorusBlock ∧
      Nonempty (Orientation 3 TorusBlock) ∧ IsIrreducible TorusBlock ∧ IsClosed P ∧
      P ⊆ boundary 3 TorusBlock ∧ IsTopologicalManifold 2 ↥P ∧ IsPi1Injective P :=
  have := HoledTorus.compactSpace_surface
  ⟨HoledTorus.isTopologicalManifold_surface.prod_one isTopologicalManifold_unitInterval,
    inferInstance, nonempty_orientation_holedTorus, isIrreducible_holedTorus, h1, h2, h3, h4⟩

/-- The two ends satisfy the conditions. -/
theorem holedTorus_ends : IsClosed (ends HoledTorus.Surface) ∧
    ends HoledTorus.Surface ⊆ boundary 3 TorusBlock ∧
    IsTopologicalManifold 2 ↥(ends HoledTorus.Surface) ∧
    IsPi1Injective (ends HoledTorus.Surface) := by
  have := HoledTorus.compactSpace_surface
  refine ⟨isClosed_ends _, ?_, isTopologicalManifold_ends HoledTorus.isTopologicalManifold_surface,
    isPi1Injective_ends _⟩
  have h := HoledTorus.isTopologicalManifold_surface.boundary_prod_unitInterval
  change boundary 3 TorusBlock = _ at h
  rw [h]
  exact fun p hp => Or.inr hp

/-- The cylinder with a surface in its boundary. -/
theorem cylinder_pair {P : Set Cylinder} (h1 : IsClosed P) (h2 : P ⊆ boundary 3 Cylinder)
    (h3 : IsTopologicalManifold 2 ↥P) (h4 : IsPi1Injective P) :
    IsTopologicalManifold 3 Cylinder ∧ CompactSpace Cylinder ∧
      Nonempty (Orientation 3 Cylinder) ∧ IsIrreducible Cylinder ∧ IsClosed P ∧
      P ⊆ boundary 3 Cylinder ∧ IsTopologicalManifold 2 ↥P ∧ IsPi1Injective P := by
  obtain ⟨e⟩ := nonempty_homeomorph_cylinder_handlebody
  exact ⟨isTopologicalManifold_cylinder, inferInstance, nonempty_orientation_cylinder,
    fun c hc => forall_bicollar_exists_ball_of_homeomorph e.symm
      (fun _ h => exists_ball_of_bicollar_handlebody finrank_euclideanSpace_fin 0 h) c hc,
    h1, h2, h3, h4⟩

/-- The solid torus with a surface in its boundary. -/
theorem solidTorus_pair {P : Set (closedBall (0 : ℂ) 1 × Circle)} (h1 : IsClosed P)
    (h2 : P ⊆ boundary 3 (closedBall (0 : ℂ) 1 × Circle)) (h3 : IsTopologicalManifold 2 ↥P)
    (h4 : IsPi1Injective P) :
    IsTopologicalManifold 3 (closedBall (0 : ℂ) 1 × Circle) ∧
      CompactSpace (closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (Orientation 3 (closedBall (0 : ℂ) 1 × Circle)) ∧
      IsIrreducible (closedBall (0 : ℂ) 1 × Circle) ∧ IsClosed P ∧
      P ⊆ boundary 3 (closedBall (0 : ℂ) 1 × Circle) ∧ IsTopologicalManifold 2 ↥P ∧
      IsPi1Injective P :=
  ⟨isTopologicalManifold_solidTorus, inferInstance, nonempty_orientation_solidTorus,
    isIrreducible_solidTorus, h1, h2, h3, h4⟩

end FurtherTheory
