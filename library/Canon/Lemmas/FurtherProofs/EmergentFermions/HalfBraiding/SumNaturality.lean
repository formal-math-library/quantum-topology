/-
The 1-morphisms that commute with 2-cells between two transformations, and sums.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Modifications and sums of 1-morphisms

Let `θ` and `θ'` be transformations between pseudofunctors, with 2-cells `θ_a ⟶ θ'_a` and
`θ_b ⟶ θ'_b`. The 1-morphisms `a ⟶ b` that commute with the 2-cells are closed under sums.

* `CategoryTheory.Pseudofunctor.StrongTrans.commutes_of_sum`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [∀ a b : D, Preadditive (a ⟶ b)] {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} {a b : M}

/-- The 1-morphisms that commute with 2-cells are closed under sums. -/
theorem commutes_of_sum {A : θ.app a ⟶ θ'.app a} {B : θ.app b ⟶ θ'.app b} {f : a ⟶ b} {J : Type*}
    {s : Finset J} {g : J → (a ⟶ b)} (p : ∀ j, f ⟶ g j) (i : ∀ j, g j ⟶ f)
    (h : ∑ j ∈ s, F.map₂ (p j ≫ i j) ▷ θ.app b = 𝟙 _) (hg : ∀ j ∈ s, F.map (g j) ◁ B ≫
      (θ'.naturality (g j)).hom = (θ.naturality (g j)).hom ≫ A ▷ F'.map (g j)) :
    F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f := by
  rw [← Category.id_comp (F.map f ◁ B), ← Category.id_comp (θ.naturality f).hom, ← h,
    Preadditive.sum_comp, Preadditive.sum_comp, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc]
  rw [θ.naturality_naturality_assoc, whisker_exchange, ← whisker_exchange_assoc,
    θ'.naturality_naturality, reassoc_of% (hg j hj)]

end CategoryTheory.Pseudofunctor.StrongTrans
