import Canon.Lemmas.FurtherTheory.DefectTQFT.StateSumBases
import Canon.Lemmas.StateSum.SphericalHypotheses

/-!
# Bases of the state spaces of triangles

* `FurtherTheory.exists_triangleBases`: bases of the state spaces for the members of a family belong
  to a family of bases.
* `FurtherTheory.exists_dual_basis`: a basis of a state space has a dual basis for the trace.
-/

open CategoryTheory MonoidalCategory DefectTQFT TensorCat TensorNetwork
open FurtherTheory.StateSumBases

universe u v u₁

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- Bases of the state spaces for the members of a family belong to a family of bases. -/
theorem exists_triangleBases {J : Type*} {S : J → {X : C // IsSimpleObject k X}}
    (hS : Function.Injective S)
    (β : ∀ x y z, Module.Basis (Fin (Module.finrank k ((StateSum.categoryModel k C).H
      (S x) (S y) (S z)))) k ((StateSum.categoryModel k C).H (S x) (S y) (S z))) :
    ∃ b : TriangleBases k C, ∀ x y z, b (S x) (S y) (S z) = β x y z := by
  classical
  have key : ∀ X Y Z : {X : C // IsSimpleObject k X}, ∃ B : Module.Basis (Fin (Module.finrank k
      ((StateSum.categoryModel k C).H X Y Z))) k ((StateSum.categoryModel k C).H X Y Z),
      ∀ x y z, S x = X → S y = Y → S z = Z → HEq B (β x y z) := by
    intro X Y Z
    by_cases h : ∃ x y z, S x = X ∧ S y = Y ∧ S z = Z
    · obtain ⟨x, y, z, rfl, rfl, rfl⟩ := h
      refine ⟨β x y z, fun x' y' z' hx hy hz => ?_⟩
      obtain rfl := hS hx
      obtain rfl := hS hy
      obtain rfl := hS hz
      rfl
    · exact ⟨Module.finBasis k _, fun x y z hx hy hz => absurd ⟨x, y, z, hx, hy, hz⟩ h⟩
  choose b hb using key
  exact ⟨b, fun x y z => eq_of_heq (hb _ _ _ x y z rfl rfl rfl)⟩

/-- A basis of the states of a triangle has a dual basis for the trace. -/
theorem exists_dual_basis (hC : IsNonDegenerate C) (b : TriangleBases k C)
    (X Y Z : {Y : C // IsSimpleObject k Y}) :
    ∃ D : Fin (Module.finrank k ((StateSum.categoryModel k C).H X Y Z)) → ((X : C) ⊗ Z ⟶ (Y : C)),
      IsDualPair (StateSum.tracePairing (StateSum.sphericalTrace k) _ _) (b X Y Z) D ∧
      ∀ v j, StateSum.tracePairing (StateSum.sphericalTrace k) _ _ v (D j) =
        (b X Y Z).repr v j := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
  obtain ⟨B, B', hB⟩ := StateSum.exists_isDualPair_tracePairing k
    IsAdditiveSpherical.algebraMap_bijective hC (Y : C) ((X : C) ⊗ Z)
  rw [← StateSum.sphericalTrace_eq_scalarTraceForm] at hB
  exact hB.exists_dual_of_basis (b X Y Z)

end FurtherTheory

end
