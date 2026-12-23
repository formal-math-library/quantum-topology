import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.MoveIso

/-!
# Rebracketings of rows along other tracks

* `FurtherTheory.GraphHQFT.moveIso_naturality`: the comparison of the object of a row with its image
  under the action is natural in rebracketings.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u v₂ u₂

noncomputable section

namespace FurtherTheory.GraphHQFT

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- Morphisms to the images of three objects under a monoidal functor, rebracketed. -/
theorem associator_hom_tensorHom_μ {A B E : D} {X Y Z : C} (a : A ⟶ F.obj X) (b : B ⟶ F.obj Y)
    (c : E ⟶ F.obj Z) :
    (α_ A B E).hom ≫ (a ⊗ₘ (b ⊗ₘ c) ≫ μ F Y Z) ≫ μ F X (Y ⊗ Z) =
      (((a ⊗ₘ b) ≫ μ F X Y ⊗ₘ c) ≫ μ F (X ⊗ Y) Z) ≫ F.map (α_ X Y Z).hom := by
  have h1 : (a ⊗ₘ (b ⊗ₘ c) ≫ μ F Y Z) = (a ⊗ₘ (b ⊗ₘ c)) ≫ F.obj X ◁ μ F Y Z := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : ((a ⊗ₘ b) ≫ μ F X Y ⊗ₘ c) = ((a ⊗ₘ b) ⊗ₘ c) ≫ μ F X Y ▷ F.obj Z := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, h2]
  simp

/-- Morphisms to the images of three objects under a monoidal functor, rebracketed back. -/
theorem associator_inv_tensorHom_μ {A B E : D} {X Y Z : C} (a : A ⟶ F.obj X) (b : B ⟶ F.obj Y)
    (c : E ⟶ F.obj Z) :
    (α_ A B E).inv ≫ ((a ⊗ₘ b) ≫ μ F X Y ⊗ₘ c) ≫ μ F (X ⊗ Y) Z =
      ((a ⊗ₘ (b ⊗ₘ c) ≫ μ F Y Z) ≫ μ F X (Y ⊗ Z)) ≫ F.map (α_ X Y Z).inv := by
  rw [← cancel_epi (α_ A B E).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
    associator_hom_tensorHom_μ]
  simp [← Functor.map_comp]

/-- A unit inserted on the left of a morphism to an image under a monoidal functor. -/
theorem leftUnitor_inv_tensorHom_μ {A : D} {X : C} (a : A ⟶ F.obj X) :
    (λ_ A).inv ≫ (ε F ⊗ₘ a) ≫ μ F (𝟙_ C) X = a ≫ F.map (λ_ X).inv := by
  rw [tensorHom_def', Category.assoc]
  simp

/-- A unit inserted on the right of a morphism to an image under a monoidal functor. -/
theorem rightUnitor_inv_tensorHom_μ {A : D} {X : C} (a : A ⟶ F.obj X) :
    (ρ_ A).inv ≫ (a ⊗ₘ ε F) ≫ μ F X (𝟙_ C) = a ≫ F.map (ρ_ X).inv := by
  rw [tensorHom_def, Category.assoc]
  simp

/-- A unit removed on the left of a morphism to an image under a monoidal functor. -/
theorem leftUnitor_hom_comp {A : D} {X : C} (a : A ⟶ F.obj X) :
    (λ_ A).hom ≫ a = ((ε F ⊗ₘ a) ≫ μ F (𝟙_ C) X) ≫ F.map (λ_ X).hom := by
  rw [← cancel_epi (λ_ A).inv, Iso.inv_hom_id_assoc, ← Category.assoc, leftUnitor_inv_tensorHom_μ]
  simp [← Functor.map_comp]

/-- A unit removed on the right of a morphism to an image under a monoidal functor. -/
theorem rightUnitor_hom_comp {A : D} {X : C} (a : A ⟶ F.obj X) :
    (ρ_ A).hom ≫ a = ((a ⊗ₘ ε F) ≫ μ F X (𝟙_ C)) ≫ F.map (ρ_ X).hom := by
  rw [← cancel_epi (ρ_ A).inv, Iso.inv_hom_id_assoc, ← Category.assoc, rightUnitor_inv_tensorHom_μ]
  simp [← Functor.map_comp]

/-- Two commutative squares over a monoidal functor, side by side. -/
theorem tensorHom_comp_μ {A A' B B' : D} {X X' Y Y' : C} {a : A ⟶ F.obj X} {a' : A' ⟶ F.obj X'}
    {b : B ⟶ F.obj Y} {b' : B' ⟶ F.obj Y'} {f : A ⟶ A'} {g : B ⟶ B'} {f' : X ⟶ X'} {g' : Y ⟶ Y'}
    (h : f ≫ a' = a ≫ F.map f') (h' : g ≫ b' = b ≫ F.map g') :
    (f ⊗ₘ g) ≫ (a' ⊗ₘ b') ≫ μ F X' Y' = ((a ⊗ₘ b) ≫ μ F X Y) ≫ F.map (f' ⊗ₘ g') := by
  rw [tensorHom_comp_tensorHom_assoc, h, h']
  simp [← tensorHom_comp_tensorHom]

/-- A commutative square over a monoidal functor with an object on its left. -/
theorem whiskerLeft_comp_μ {A B B' : D} {X Y Y' : C} {a : A ⟶ F.obj X} {b : B ⟶ F.obj Y}
    {b' : B' ⟶ F.obj Y'} {g : B ⟶ B'} {g' : Y ⟶ Y'} (h : g ≫ b' = b ≫ F.map g') :
    A ◁ g ≫ (a ⊗ₘ b') ≫ μ F X Y' = ((a ⊗ₘ b) ≫ μ F X Y) ≫ F.map (X ◁ g') := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact tensorHom_comp_μ F (by simp) h

/-- A commutative square over a monoidal functor with an object on its right. -/
theorem whiskerRight_comp_μ {A A' B : D} {X X' Y : C} {a : A ⟶ F.obj X} {a' : A' ⟶ F.obj X'}
    {b : B ⟶ F.obj Y} {f : A ⟶ A'} {f' : X ⟶ X'} (h : f ≫ a' = a ≫ F.map f') :
    f ▷ B ≫ (a' ⊗ₘ b) ≫ μ F X' Y = ((a ⊗ₘ b) ≫ μ F X Y) ≫ F.map (f' ▷ Y) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact tensorHom_comp_μ F h (by simp)

end Functor

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C]

/-- The object of a rebracketing on the right of a row. -/
theorem rowFunctor_map_whiskerLeft (X : Row S) {Y Z : Row S} (s : Y ⟶ Z) :
    (rowFunctor S).map (X ◁ s) = ((rowFunctor S).obj X ◁ (rowFunctor S).map s :
      (rowFunctor S).obj X ⊗ (rowFunctor S).obj Y ⟶
        (rowFunctor S).obj X ⊗ (rowFunctor S).obj Z) := by
  induction s using Quotient.inductionOn
  rfl

/-- The object of a rebracketing on the left of a row. -/
theorem rowFunctor_map_whiskerRight {X Y : Row S} (s : X ⟶ Y) (Z : Row S) :
    (rowFunctor S).map (s ▷ Z) = ((rowFunctor S).map s ▷ (rowFunctor S).obj Z :
      (rowFunctor S).obj X ⊗ (rowFunctor S).obj Z ⟶
        (rowFunctor S).obj Y ⊗ (rowFunctor S).obj Z) := by
  induction s using Quotient.inductionOn
  rfl

omit [RightRigidCategory C] in
/-- A further detour before a rebracketing on the right of a row. -/
theorem moveRow_map_whiskerLeft (g : G) (X : Row S) {Y Z : Row S} (s : Y ⟶ Z) :
    (moveRow S g).map (X ◁ s) = (moveRow S g).obj X ◁ (moveRow S g).map s := by
  induction s using Quotient.inductionOn
  rfl

omit [RightRigidCategory C] in
/-- A further detour before a rebracketing on the left of a row. -/
theorem moveRow_map_whiskerRight (g : G) {X Y : Row S} (s : X ⟶ Y) (Z : Row S) :
    (moveRow S g).map (s ▷ Z) = (moveRow S g).map s ▷ (moveRow S g).obj Z := by
  induction s using Quotient.inductionOn
  rfl

/-- **The comparison of the object of a row with its image under the action is natural in
rebracketings.** -/
theorem moveIso_naturality (g : G) {X Y : Row S} (s : X ⟶ Y) :
    (rowFunctor S).map ((moveRow S g).map s) ≫ (moveIso g Y).hom =
      (moveIso g X).hom ≫ (S.action.F g).map ((rowFunctor S).map s) := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => simp
  | α_hom X Y Z => exact associator_hom_tensorHom_μ _ _ _ _
  | α_inv X Y Z => exact associator_inv_tensorHom_μ _ _ _ _
  | l_hom X => exact leftUnitor_hom_comp _ _
  | l_inv X => exact leftUnitor_inv_tensorHom_μ _ _
  | ρ_hom X => exact rightUnitor_hom_comp _ _
  | ρ_inv X => exact rightUnitor_inv_tensorHom_μ _ _
  | comp s t hs ht => simp only [Functor.map_comp, Category.assoc, ht, reassoc_of% hs]
  | @whiskerLeft X Y Z s hs =>
    have h := whiskerLeft_comp_μ (S.action.F g) (a := (moveIso g X).hom) hs
    rw [rowFunctor_map_whiskerLeft, moveRow_map_whiskerLeft]
    refine Eq.trans (congrArg (· ≫ _) (rowFunctor_map_whiskerLeft _ _)) h
  | @whiskerRight X Y s Z hs =>
    have h := whiskerRight_comp_μ (S.action.F g) (b := (moveIso g Z).hom) hs
    rw [rowFunctor_map_whiskerRight, moveRow_map_whiskerRight]
    refine Eq.trans (congrArg (· ≫ _) (rowFunctor_map_whiskerRight _ _)) h

end FurtherTheory.GraphHQFT

end
