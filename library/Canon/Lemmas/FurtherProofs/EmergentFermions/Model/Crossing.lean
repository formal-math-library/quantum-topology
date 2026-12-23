import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Crossings of objects

In a monoidal category let a line change from `A'` to `A` when an object passes it from the left to
the right. Crossings of two objects compose, and a pair of morphisms may slide through a crossing.
In a braided category the interchange slides when the second object crosses by the braiding.

## Main definitions

* `FurtherProofs.EmergentFermions.crossTensor`: two objects cross a line.
* `FurtherProofs.EmergentFermions.crossPair`: an object crosses two lines.
* `FurtherProofs.EmergentFermions.Slides`: morphisms that slide through crossings.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- Two objects cross a line, one after the other. -/
@[simps!]
def crossTensor {X X' Y Y' A A' A'' : M} (s : X ⊗ A' ≅ A ⊗ X') (t : Y ⊗ A'' ≅ A' ⊗ Y') :
    (X ⊗ Y) ⊗ A'' ≅ A ⊗ (X' ⊗ Y') :=
  α_ X Y A'' ≪≫ whiskerLeftIso X t ≪≫ (α_ X A' Y').symm ≪≫ whiskerRightIso s Y' ≪≫ α_ A X' Y'

/-- An object crosses two lines, one after the other. -/
@[simps!]
def crossPair {X Y Z A A' B B' : M} (s : X ⊗ A' ≅ A ⊗ Y) (t : Y ⊗ B' ≅ B ⊗ Z) :
    X ⊗ (A' ⊗ B') ≅ (A ⊗ B) ⊗ Z :=
  (α_ X A' B').symm ≪≫ whiskerRightIso s B' ≪≫ α_ A Y B' ≪≫ whiskerLeftIso A t ≪≫ (α_ A B Z).symm

/-- Two morphisms slide through a crossing. -/
def Slides {X X' Y Y' A A' : M} (η : X ⟶ Y) (η' : X' ⟶ Y') (s : X ⊗ A' ≅ A ⊗ X')
    (t : Y ⊗ A' ≅ A ⊗ Y') : Prop :=
  η ▷ A' ≫ t.hom = s.hom ≫ A ◁ η'

/-- The interchange of two tensor products. -/
@[simps]
def interchange [BraidedCategory M] (X Y Z W : M) : (X ⊗ Y) ⊗ (Z ⊗ W) ≅ (X ⊗ Z) ⊗ (Y ⊗ W) where
  hom := tensorμ X Y Z W
  inv := tensorδ X Y Z W
  hom_inv_id := tensorμ_tensorδ _ _ _ _
  inv_hom_id := tensorδ_tensorμ _ _ _ _

theorem braiding_tensor_left [BraidedCategory M] (X Y A : M) :
    β_ (X ⊗ Y) A = crossTensor (β_ X A) (β_ Y A) := by
  ext
  simp [BraidedCategory.braiding_tensor_left_hom]

/-- Two objects cross two lines: first one object crosses both or first both cross one line. -/
theorem crossPair_crossTensor {A A' A'' B B' B'' X X₁ X₂ Y Y₁ Y₂ : M} (s : X ⊗ A' ≅ A ⊗ X₁)
    (t : Y ⊗ A'' ≅ A' ⊗ Y₁) (s' : X₁ ⊗ B' ≅ B ⊗ X₂) (t' : Y₁ ⊗ B'' ≅ B' ⊗ Y₂) :
    crossPair (crossTensor s t) (crossTensor s' t') =
      crossTensor (crossPair s s') (crossPair t t') := by
  ext
  simp only [crossTensor_hom, crossPair_hom]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ t.hom ▷ B'' ⊗≫ (s.hom ▷ (Y₁ ⊗ B'') ≫ (A ⊗ X₁) ◁ t'.hom) ⊗≫
        A ◁ s'.hom ▷ Y₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

theorem crossTensor_whiskerRight {A A' A'' X X' Y Y' Z W : M} (e : X ≅ Y) (s : Y ⊗ A' ≅ A ⊗ Z)
    (e' : X' ≅ Y') (t : Y' ⊗ A'' ≅ A' ⊗ W) :
    crossTensor (whiskerRightIso e A' ≪≫ s) (whiskerRightIso e' A'' ≪≫ t) =
      whiskerRightIso (e ⊗ᵢ e') A'' ≪≫ crossTensor s t := by
  ext
  simp only [crossTensor_hom, Iso.trans_hom, whiskerRightIso_hom, tensorIso_hom,
    MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ X ◁ e'.hom ▷ A'' ⊗≫ (X ◁ t.hom ≫ e.hom ▷ (A' ⊗ W)) ⊗≫ s.hom ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

namespace Slides

variable {X X' Y Y' Z Z' W W' A A' A'' A''' : M}

theorem id (s : X ⊗ A' ≅ A ⊗ X') : Slides (𝟙 X) (𝟙 X') s s := by
  simp [Slides]

theorem comp {η : X ⟶ Y} {η' : X' ⟶ Y'} {θ : Y ⟶ Z} {θ' : Y' ⟶ Z'} {s : X ⊗ A' ≅ A ⊗ X'}
    {t : Y ⊗ A' ≅ A ⊗ Y'} {u : Z ⊗ A' ≅ A ⊗ Z'} (h : Slides η η' s t) (h' : Slides θ θ' t u) :
    Slides (η ≫ θ) (η' ≫ θ') s u := by
  unfold Slides at *
  rw [comp_whiskerRight, Category.assoc, h', reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp]

/-- Morphisms slide through crossings of isomorphic objects. -/
theorem conj {e : X ≅ Y} {e' : Z ≅ W} {s : Y ⊗ A' ≅ A ⊗ X'} {t : W ⊗ A' ≅ A ⊗ Z'} {η : X ⟶ Z}
    {ξ : Y ⟶ W} {ξ' : X' ⟶ Z'} (h : Slides ξ ξ' s t) (hη : η ≫ e'.hom = e.hom ≫ ξ) :
    Slides η ξ' (whiskerRightIso e A' ≪≫ s) (whiskerRightIso e' A' ≪≫ t) := by
  unfold Slides at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, hη, comp_whiskerRight_assoc, h]

theorem inv {η : X ≅ Y} {η' : X' ≅ Y'} {s : X ⊗ A' ≅ A ⊗ X'} {t : Y ⊗ A' ≅ A ⊗ Y'}
    (h : Slides η.hom η'.hom s t) : Slides η.inv η'.inv t s := by
  unfold Slides at *
  rw [← cancel_epi (η.hom ▷ A'), ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

theorem tensor {η : X ⟶ Y} {η' : X' ⟶ Y'} {θ : Z ⟶ W} {θ' : Z' ⟶ W'} {s : X ⊗ A' ≅ A ⊗ X'}
    {t : Y ⊗ A' ≅ A ⊗ Y'} {s' : Z ⊗ A'' ≅ A' ⊗ Z'} {t' : W ⊗ A'' ≅ A' ⊗ W'}
    (h : Slides η η' s t) (h' : Slides θ θ' s' t') :
    Slides (η ⊗ₘ θ) (η' ⊗ₘ θ') (crossTensor s s') (crossTensor t t') := by
  unfold Slides at *
  calc
    _ = 𝟙 _ ⊗≫ η ▷ Z ▷ A'' ⊗≫ Y ◁ (θ ▷ A'' ≫ t'.hom) ⊗≫ t.hom ▷ W' ⊗≫ 𝟙 _ := by
      rw [crossTensor_hom, MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ (Z ⊗ A'') ≫ Y ◁ s'.hom) ⊗≫ Y ◁ A' ◁ θ' ⊗≫ t.hom ▷ W' ⊗≫ 𝟙 _ := by
      rw [h']
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s'.hom ⊗≫ (η ▷ A' ▷ Z' ≫ (Y ⊗ A') ◁ θ') ⊗≫ t.hom ▷ W' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s'.hom ⊗≫ (X ⊗ A') ◁ θ' ⊗≫ (η ▷ A' ≫ t.hom) ▷ W' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s'.hom ⊗≫ ((X ⊗ A') ◁ θ' ≫ s.hom ▷ W') ⊗≫ A ◁ η' ▷ W' ⊗≫ 𝟙 _ := by
      rw [h]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ s'.hom ⊗≫ s.hom ▷ Z' ⊗≫ A ◁ (X' ◁ θ' ≫ η' ▷ W') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange, crossTensor_hom, MonoidalCategory.tensorHom_def]
      monoidal

theorem whiskerLeft {θ : Z ⟶ W} {θ' : Z' ⟶ W'} (s : X ⊗ A' ≅ A ⊗ X') {s' : Z ⊗ A'' ≅ A' ⊗ Z'}
    {t' : W ⊗ A'' ≅ A' ⊗ W'} (h : Slides θ θ' s' t') :
    Slides (X ◁ θ) (X' ◁ θ') (crossTensor s s') (crossTensor s t') := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom]
  exact (Slides.id s).tensor h

theorem whiskerRight {η : X ⟶ Y} {η' : X' ⟶ Y'} {s : X ⊗ A' ≅ A ⊗ X'} {t : Y ⊗ A' ≅ A ⊗ Y'}
    (h : Slides η η' s t) (s' : Z ⊗ A'' ≅ A' ⊗ Z') :
    Slides (η ▷ Z) (η' ▷ Z') (crossTensor s s') (crossTensor t s') := by
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id]
  exact h.tensor (Slides.id s')

theorem associator (s : X ⊗ A' ≅ A ⊗ X') (t : Y ⊗ A'' ≅ A' ⊗ Y') (u : Z ⊗ A''' ≅ A'' ⊗ Z') :
    Slides (α_ X Y Z).hom (α_ X' Y' Z').hom (crossTensor (crossTensor s t) u)
      (crossTensor s (crossTensor t u)) := by
  unfold Slides
  simp only [crossTensor_hom]
  monoidal

variable [BraidedCategory M]

theorem braiding (X : M) (t : Y ⊗ A' ≅ A ⊗ Y') :
    Slides (β_ X Y).hom (β_ X Y').hom (crossTensor (β_ X A) t) (crossTensor t (β_ X A')) := by
  unfold Slides
  simp only [crossTensor_hom]
  have h := BraidedCategory.braiding_naturality_right X t.hom
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h ⊢
  rw [← cancel_epi (α_ X Y A').inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [← cancel_mono (α_ A Y' X).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]

/-- The interchange slides when the second object crosses by the braiding. -/
theorem tensorμ {s : X ⊗ A' ≅ A ⊗ X'} {t : Z ⊗ A'' ≅ A' ⊗ Z'} {u : W ⊗ A''' ≅ A'' ⊗ W'} (Y : M) :
    Slides (MonoidalCategory.tensorμ X Y Z W) (MonoidalCategory.tensorμ X' Y Z' W')
      (crossTensor (crossTensor s (β_ Y A')) (crossTensor t u))
      (crossTensor (crossTensor s t) (crossTensor (β_ Y A'') u)) :=
  (Slides.associator s (β_ Y A') (crossTensor t u)).comp <|
    (Slides.whiskerLeft s (Slides.associator (β_ Y A') t u).inv).comp <|
      (Slides.whiskerLeft s ((Slides.braiding Y t).whiskerRight u)).comp <|
        (Slides.whiskerLeft s (Slides.associator t (β_ Y A'') u)).comp
          (Slides.associator s t (crossTensor (β_ Y A'') u)).inv

end Slides

end FurtherProofs.EmergentFermions
