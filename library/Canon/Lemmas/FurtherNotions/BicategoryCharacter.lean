/-
Characters of a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Characters of a bicategory

A character of a bicategory is an automorphism of every 1-morphism that commutes with all
2-morphisms and is multiplicative, like the character of a group by which the homogeneous objects of
a graded category are multiplied. A transformation between pseudofunctors is still one when its
naturality 2-isomorphisms are multiplied by a character.

## Main definitions

* `FurtherNotions.BicategoryCharacter.Character`: the characters of a bicategory.
* `FurtherNotions.BicategoryCharacter.Character.mul`: a transformation times a character.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FurtherNotions.BicategoryCharacter

/-- A **character** of a bicategory: an automorphism of every 1-morphism that commutes with all
2-morphisms and is multiplicative. -/
@[ext]
structure Character (B : Type u₂) [Bicategory.{w₂, v₂} B] where
  /-- The automorphism of a 1-morphism. -/
  app {X Y : B} (f : X ⟶ Y) : f ≅ f
  naturality {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) : (app f).hom ≫ η = η ≫ (app g).hom
  app_id (X : B) : (app (𝟙 X)).hom = 𝟙 _
  app_comp {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (app (f ≫ g)).hom = (app f).hom ▷ g ≫ f ◁ (app g).hom

namespace Character

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The character that changes nothing. -/
def one : Character B where
  app f := Iso.refl f
  naturality η := (Category.id_comp η).trans (Category.comp_id η).symm
  app_id _ := rfl
  app_comp f g := by simp

instance : Inhabited (Character B) := ⟨one⟩

variable {F G : A ⥤ᵖ B}

/-- **A transformation times a character** is a transformation with the same components. -/
def mul (s : Character B) (t : F ⟶ G) : F ⟶ G where
  app := t.app
  naturality {X Y} f := whiskerRightIso (s.app (F.map f)) (t.app Y) ≪≫ t.naturality f
  naturality_naturality {X Y f g} η := by
    have h : F.map₂ η ▷ t.app Y ≫ (s.app (F.map g)).hom ▷ t.app Y =
        (s.app (F.map f)).hom ▷ t.app Y ≫ F.map₂ η ▷ t.app Y := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, s.naturality]
    simp only [Iso.trans_hom, whiskerRightIso_hom, reassoc_of% h, Category.assoc,
      Pseudofunctor.StrongTrans.naturality_naturality]
  naturality_id X := by
    have h : (s.app (F.map (𝟙 X))).hom = 𝟙 _ := by
      rw [← cancel_mono (F.mapId X).hom, s.naturality, s.app_id, Category.comp_id, Category.id_comp]
    simp only [Iso.trans_hom, whiskerRightIso_hom, h, id_whiskerRight, Category.id_comp,
      Pseudofunctor.StrongTrans.naturality_id]
  naturality_comp {X Y Z} f g := by
    have h : (s.app (F.map (f ≫ g))).hom ▷ t.app Z ≫ (F.mapComp f g).hom ▷ t.app Z =
        (F.mapComp f g).hom ▷ t.app Z ≫ (s.app (F.map f)).hom ▷ F.map g ▷ t.app Z ≫
          (F.map f ◁ (s.app (F.map g)).hom) ▷ t.app Z := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, s.naturality, s.app_comp]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc, reassoc_of% h,
      Pseudofunctor.StrongTrans.naturality_comp, comp_whiskerRight, Bicategory.whiskerLeft_comp,
      ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, whisker_assoc,
      associator_naturality_left_assoc, Iso.inv_hom_id_assoc]

end Character

end FurtherNotions.BicategoryCharacter
