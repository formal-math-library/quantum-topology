/-
Trivalent vertices given by morphisms to products of two.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.RecouplingTetrahedron
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.BentVertices

/-!
# The vertex of a morphism to a product of two

With an isomorphism `E ≅ D'` to a dual `D'` of `D` a morphism `s : D ⟶ A ⊗ B` is a vector of the
vertex with the legs `A`, `B`, `E`.

* A morphism `A ⟶ D ⊗ X` with a morphism from `X` to a dual of `B` is a vector of the same vertex as
  the morphism `A ⊗ B ⟶ D` that it gives (`Pivotal.ofSplit_comp_eq_ofJoin`).
* With isomorphisms `A' ≅ Aᘁ` and `D ≅ D'ᘁ` the cyclic isomorphism takes the vector of
  `s : D' ⟶ A ⊗ B` to that of `s' : A' ⟶ B ⊗ D` when the two morphisms make the same morphism
  `A' ⊗ D' ⟶ B` (`CategoryTheory.PivotalCategoryB.rotateFirst_ofSplit`).
-/

open CategoryTheory MonoidalCategory PivotalCategoryB

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vertex of a morphism to a product of two with its first leg bent down and its last leg
lowered is that morphism with the first factor lowered. -/
theorem lower_splitFirst_ofSplit {A B X : C} (X' A' : C) [ExactPairing X X'] [ExactPairing A A']
    (s : X ⟶ A ⊗ B) :
    splitFirst A' (ofSplit X' s) ▷ X ≫ (α_ B X' X).hom ≫ B ◁ ε_ X X' ≫ (ρ_ B).hom =
      A' ◁ s ≫ (α_ A' A B).inv ≫ ε_ A A' ▷ B ≫ (λ_ B).hom := by
  dsimp only [splitFirst, ofSplit]
  calc
    _ = 𝟙 _ ⊗≫ A' ◁ η_ X X' ▷ X ⊗≫ A' ◁ (s ▷ (X' ⊗ X)) ⊗≫
          (ε_ A A' ▷ (B ⊗ (X' ⊗ X)) ≫ 𝟙_ C ◁ (B ◁ ε_ X X')) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A' ◁ η_ X X' ▷ X ⊗≫ A' ◁ (s ▷ (X' ⊗ X) ≫ (A ⊗ B) ◁ ε_ X X') ⊗≫
          ε_ A A' ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A' ◁ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ⊗≫ A' ◁ s ⊗≫ ε_ A A' ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Bending the first leg down commutes with morphisms of the other legs. -/
theorem splitFirst_comp {A W W' : C} (A' : C) [ExactPairing A A'] (x : 𝟙_ C ⟶ A ⊗ W) (g : W ⟶ W') :
    splitFirst A' (x ≫ A ◁ g) = splitFirst A' x ≫ g := by
  simp only [splitFirst, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- The vertex of a morphism `A ⟶ D ⊗ X` is that of a morphism `A ⊗ B ⟶ D` when `X` is mapped to the
dual of `B`. -/
theorem ofSplit_comp_eq_ofJoin {A B D X : C} (A' B' : C) [ExactPairing A A'] [ExactPairing B B']
    (s : A ⟶ D ⊗ X) (w : X ⟶ B') :
    ofSplit A' s ≫ (𝟙 D ⊗ₘ (w ⊗ₘ 𝟙 A')) =
      ofJoin A' B' (s ▷ B ≫ (α_ D X B).hom ≫ D ◁ (w ▷ B ≫ ε_ B B') ≫ (ρ_ D).hom) := by
  dsimp only [ofSplit, ofJoin]
  calc
    _ = η_ A A' ≫ (s ≫ D ◁ w) ▷ A' ≫ (α_ D B' A').hom := by simp
    _ = 𝟙 _ ⊗≫ η_ A A' ⊗≫ (s ≫ D ◁ w) ▷ A' ⊗≫ D ◁ (B' ◁ η_ B B' ⊗≫ ε_ B B' ▷ B') ▷ A' ⊗≫ 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ η_ A A' ⊗≫ ((s ≫ D ◁ w) ▷ 𝟙_ C ≫ (D ⊗ B') ◁ η_ B B') ▷ A' ⊗≫
          D ◁ (ε_ B B' ▷ B') ▷ A' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ A A' ⊗≫ (A ◁ η_ B B') ▷ A' ⊗≫ (s ▷ B ≫ (α_ D X B).hom ≫
          D ◁ (w ▷ B ≫ ε_ B B') ≫ (ρ_ D).hom) ▷ (B' ⊗ A') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.tensor_coevaluation]; monoidal

/-- An isomorphism of the last of three factors cancels. -/
theorem comp_inv_hom {X A B B' D E : C} (x : X ⟶ A ⊗ (B ⊗ D)) (f : B ⟶ B') (w : E ≅ D) :
    (x ≫ (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ w.inv))) ≫ (𝟙 A ⊗ₘ (f ⊗ₘ w.hom)) = x ≫ (𝟙 A ⊗ₘ (f ⊗ₘ 𝟙 D)) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.id_comp, Iso.inv_hom_id]

/-- The vertex of a morphism that is not zero. -/
theorem ofSplit_comp_ne_zero_iff [Preadditive C] [MonoidalPreadditive C] {A B D E : C} (D' : C)
    [ExactPairing D D'] (w : E ≅ D') {s : D ⟶ A ⊗ B} :
    ofSplit D' s ≫ (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ w.inv)) ≠ 0 ↔ s ≠ 0 := by
  refine not_congr ((Preadditive.IsIso.comp_right_eq_zero _ _).trans ⟨fun h => ?_, fun h => ?_⟩)
  · rw [← splitLast_ofSplit D' s, h]
    simp [splitLast]
  · simp [h, ofSplit]

end Pivotal

namespace CategoryTheory.PivotalCategoryB

open Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- The cyclic isomorphism takes the vertex of `s` to the vertex of `s'` when lowering the first
factor of `s` and lowering the last factor of `s'` give the same morphism. -/
theorem rotateFirst_ofSplit {A A' B D D' : C} {s : D' ⟶ A ⊗ B} {s' : A' ⟶ B ⊗ D}
    (wA : A ≅ (A'ᘁ : C)) (wA' : A' ≅ (Aᘁ : C)) (wD : D ≅ (D'ᘁ : C))
    (hA : wA.hom ▷ A' ≫ ε_ A' (A'ᘁ : C) =
      A ◁ wA'.hom ≫ (pivotalIso A).hom ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C))
    (h : A' ◁ s ≫ (α_ A' A B).inv ≫ (wA'.hom ▷ A ≫ ε_ A (Aᘁ : C)) ▷ B ≫ (λ_ B).hom =
      s' ▷ D' ≫ (α_ B D D').hom ≫ B ◁ (wD.hom ▷ D' ≫ ε_ D' (D'ᘁ : C)) ≫ (ρ_ B).hom) :
    rotateFirst (Aᘁ : C) (ofSplit (D'ᘁ : C) s ≫ (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ wD.inv))) =
      ofSplit (A'ᘁ : C) s' ≫ (𝟙 B ⊗ₘ (𝟙 D ⊗ₘ wA.inv)) := by
  refine (SpineCalculus.bijective_splitLast (Aᘁ : C)).1 ?_
  rw [splitLast_rotateFirst, ← cancel_epi wA'.hom,
    splitLast_naturality A' (Aᘁ : C) (𝟙 B) (𝟙 D) wA.inv wA'.hom ?_, splitLast_ofSplit]
  · rw [← cancel_mono (B ◁ wD.hom)]
    refine (tensorRightHomEquiv A' D' (D'ᘁ : C) B).symm.injective ?_
    have e : ofSplit (D'ᘁ : C) s ≫ (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ wD.inv)) =
        ofSplit (D'ᘁ : C) s ≫ A ◁ (B ◁ wD.inv) := by simp
    rw [e, splitFirst_comp]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, tensorRightHomEquiv,
      Equiv.coe_fn_symm_mk, id_tensorHom_id]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h ⊢
    rw [lower_splitFirst_ofSplit, ← whisker_exchange_assoc, associator_naturality_middle_assoc, ← h,
      associator_inv_naturality_left_assoc]
  · rw [leftDualPairing_evaluation, MonoidalCategory.tensorHom_def wA.inv wA'.hom, Category.assoc,
      ← hA, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end CategoryTheory.PivotalCategoryB
