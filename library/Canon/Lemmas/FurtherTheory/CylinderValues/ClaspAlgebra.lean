/-
Linked arcs and circles in a braided category.
-/
import Canon.Lemmas.Pivotal.LeftLoop
import Canon.Lemmas.Pivotal.CupSlide

/-!
# Linked arcs and circles in a braided category

An arc that is born above another arc and linked with it by an endomorphism of their inner legs is a
clasp.  A clasp above a clasp is a clasp whose inner legs are linked by a circle, and when the
circle links one leg by the double braiding and the other by its inverse, it encircles both legs.

## Main definitions

* `FurtherTheory.CylinderValues.linkedArcs`, `FurtherTheory.CylinderValues.linkedCircle`,
  `FurtherTheory.CylinderValues.circleBetween`.

## Main results

* `FurtherTheory.CylinderValues.linkedArcs_comp_linkedArcs`.
* `FurtherTheory.CylinderValues.circleBetween_monodromy`.
-/

open CategoryTheory MonoidalCategory Pivotal

namespace FurtherTheory.CylinderValues

section monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- An arc `η` is born on the left of an arc that ends in `e`, and their inner legs are linked by
`m`. -/
def linkedArcs {A A' P P' : C} (η : 𝟙_ C ⟶ A ⊗ A') (m : A' ⊗ P ⟶ A' ⊗ P) (e : P ⊗ P' ⟶ 𝟙_ C) :
    P ⊗ P' ⟶ A ⊗ A' :=
  𝟙 _ ⊗≫ η ▷ (P ⊗ P') ⊗≫ A ◁ m ▷ P' ⊗≫ (A ⊗ A') ◁ e ⊗≫ 𝟙 _

/-- A circle on the right of the strand `w`, whose left leg is linked with it by `g`. -/
def linkedCircle {w R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (g : w ⊗ R ⟶ w ⊗ R) (e : R ⊗ R' ⟶ 𝟙_ C) :
    w ⟶ w :=
  (ρ_ w).inv ≫ w ◁ η ≫ (α_ w R R').inv ≫ g ▷ R' ≫ (α_ w R R').hom ≫ w ◁ e ≫ (ρ_ w).hom

/-- A circle between the strands `X` and `Y`, whose legs are linked with them by `m₂` and `m₁`. -/
def circleBetween {X Y R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (m₁ : R' ⊗ Y ⟶ R' ⊗ Y) (m₂ : X ⊗ R ⟶ X ⊗ R)
    (e : R ⊗ R' ⟶ 𝟙_ C) : X ⊗ Y ⟶ X ⊗ Y :=
  𝟙 _ ⊗≫ X ◁ η ▷ Y ⊗≫ (X ⊗ R) ◁ m₁ ⊗≫ m₂ ▷ (R' ⊗ Y) ⊗≫ X ◁ e ▷ Y ⊗≫ 𝟙 _

/-- The composite of two clasps is a clasp whose inner legs are linked by a circle. -/
theorem linkedArcs_comp_linkedArcs {A A' B B' P P' : C} (η : 𝟙_ C ⟶ A ⊗ A') (m₁ : A' ⊗ P ⟶ A' ⊗ P)
    (e : P ⊗ P' ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ B ⊗ B') (m₂ : B' ⊗ A ⟶ B' ⊗ A) (e' : A ⊗ A' ⟶ 𝟙_ C) :
    linkedArcs η m₁ e ≫ linkedArcs η' m₂ e' = linkedArcs η' (circleBetween η m₁ m₂ e') e := by
  unfold linkedArcs circleBetween
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (𝟙 (P ⊗ P') ⊗≫ η ▷ (P ⊗ P') ⊗≫ A ◁ m₁ ▷ P' ⊗≫ (A ⊗ A') ◁ e ⊗≫
        𝟙 (A ⊗ A')) ≫ η' ▷ (A ⊗ A')) ⊗≫ B ◁ m₂ ▷ A' ⊗≫ (B ⊗ B') ◁ e' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η' ▷ (P ⊗ P') ⊗≫ B ◁ (𝟙 (B' ⊗ P) ⊗≫ B' ◁ η ▷ P ⊗≫ (B' ⊗ A) ◁ m₁) ▷ P' ⊗≫
        ((B ⊗ ((B' ⊗ A) ⊗ A')) ◁ e ≫ (B ◁ m₂ ▷ A' ⊗≫ (B ⊗ B') ◁ e' ⊗≫ 𝟙 (B ⊗ B')) ▷ 𝟙_ C) ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Endomorphisms of the strand and of the left leg of the circle after the linking. -/
theorem linkedCircle_comp_tensorHom {w R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (g : w ⊗ R ⟶ w ⊗ R) (a : w ⟶ w)
    (b : R ⟶ R) (e : R ⊗ R' ⟶ 𝟙_ C) :
    linkedCircle η (g ≫ (a ⊗ₘ b)) e = linkedCircle η g (b ▷ R' ≫ e) ≫ a := by
  unfold linkedCircle
  calc
    _ = 𝟙 _ ⊗≫ w ◁ η ⊗≫ g ▷ R' ⊗≫ (a ▷ (R ⊗ R') ≫ w ◁ (b ▷ R' ≫ e)) ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- An endomorphism of the left strand of a chain after the linking of the left leg. -/
theorem circleBetween_comp_tensorHom {X Y R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (m₁ : R' ⊗ Y ⟶ R' ⊗ Y)
    (m₂ : X ⊗ R ⟶ X ⊗ R) (a : X ⟶ X) (b : R ⟶ R) (e : R ⊗ R' ⟶ 𝟙_ C) :
    circleBetween η m₁ (m₂ ≫ (a ⊗ₘ b)) e = circleBetween η m₁ m₂ (b ▷ R' ≫ e) ≫ a ▷ Y := by
  unfold circleBetween
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η ▷ Y ⊗≫ (X ⊗ R) ◁ m₁ ⊗≫ m₂ ▷ (R' ⊗ Y) ⊗≫
        (a ▷ (R ⊗ R') ≫ X ◁ (b ▷ R' ≫ e)) ▷ Y ⊗≫ 𝟙 _ := by
      rw [tensorHom_def]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- An endomorphism of the first strand of the lower arc after the linking. -/
theorem linkedArcs_comp_whiskerLeft {A A' P P' : C} (η : 𝟙_ C ⟶ A ⊗ A') (m : A' ⊗ P ⟶ A' ⊗ P)
    (e : P ⊗ P' ⟶ 𝟙_ C) (a : P ⟶ P) :
    linkedArcs η (m ≫ A' ◁ a) e = linkedArcs η m (a ▷ P' ≫ e) := by
  unfold linkedArcs
  monoidal

end monoidal

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- **A chain round two strands is a ring round their product**: the circle whose right leg
links the right strand by the inverse double braiding, and whose left leg links the left strand by
the double braiding, encircles both. -/
theorem circleBetween_monodromy {X Y R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (e : R ⊗ R' ⟶ 𝟙_ C) :
    circleBetween η ((β_ Y R').inv ≫ (β_ R' Y).inv) (monodromy X R) e =
      linkedCircle η (monodromy (X ⊗ Y) R) e := by
  have h1 : Y ◁ η ≫ (α_ Y R R').inv ≫ (β_ Y R).hom ▷ R' =
      (ρ_ Y).hom ≫ (λ_ Y).inv ≫ η ▷ Y ≫ (α_ R R' Y).hom ≫ R ◁ (β_ Y R').inv ≫
        (α_ R Y R').inv := by
    rw [← cancel_mono ((α_ R Y R').hom ≫ R ◁ (β_ Y R').hom)]
    simp only [Category.assoc]
    rw [whiskerLeft_comp_braiding_tensor Y η]
    simp
  have h2 : (β_ R Y).hom ▷ R' ≫ (α_ Y R R').hom ≫ Y ◁ e =
      (α_ R Y R').hom ≫ R ◁ (β_ R' Y).inv ≫ (α_ R R' Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom ≫
        (ρ_ Y).inv := by
    rw [← braiding_tensor_comp_whiskerLeft Y e]
    simp
  have h3 : monodromy (X ⊗ Y) R = 𝟙 _ ⊗≫ X ◁ (β_ Y R).hom ⊗≫ monodromy X R ▷ Y ⊗≫
      X ◁ (β_ R Y).hom ⊗≫ 𝟙 _ := by
    rw [← cancel_epi (α_ X Y R).inv, ← cancel_mono (α_ X Y R).hom]
    simp only [Category.assoc]
    rw [monodromy_tensor_left X Y R]
    monoidal
  unfold linkedCircle circleBetween
  rw [h3]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η ▷ Y ⊗≫ (X ⊗ R) ◁ (β_ Y R').inv ⊗≫
        ((X ⊗ R) ◁ (β_ R' Y).inv ≫ monodromy X R ▷ (R' ⊗ Y)) ⊗≫ X ◁ e ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv ≫ η ▷ Y ≫ (α_ R R' Y).hom ≫ R ◁ (β_ Y R').inv ≫
          (α_ R Y R').inv) ⊗≫ monodromy X R ▷ (Y ⊗ R') ⊗≫
        X ◁ ((α_ R Y R').hom ≫ R ◁ (β_ R' Y).inv ≫ (α_ R R' Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom ≫
          (ρ_ Y).inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [← h1, ← h2]
      monoidal

/-- The mirror image of `circleBetween_monodromy`. -/
theorem circleBetween_monodromy_inv {X Y R R' : C} (η : 𝟙_ C ⟶ R ⊗ R') (e : R ⊗ R' ⟶ 𝟙_ C) :
    circleBetween η (monodromy R' Y) ((β_ R X).inv ≫ (β_ X R).inv) e =
      linkedCircle η ((β_ R (X ⊗ Y)).inv ≫ (β_ (X ⊗ Y) R).inv) e :=
  @circleBetween_monodromy C _ _ (reverseBraiding C) X Y R R' η e

end FurtherTheory.CylinderValues
