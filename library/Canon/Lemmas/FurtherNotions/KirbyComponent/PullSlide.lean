import Canon.Lemmas.FurtherNotions.KirbyComponent.Pull

/-!
# Slides of a strand pulled to the right edge

A strand and a closed strand beside it are cut and pulled to the right edge together. There the
slide over the closed strand is the band sum with a parallel of it, and the band slides back to
the place of the cut.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The minimum of `A ⊗ B`: the minimum of `B` inside that of `A`. -/
def cupNest {A A' B B' : C} (ηA : 𝟙_ C ⟶ A ⊗ A') (ηB : 𝟙_ C ⟶ B ⊗ B') :
    𝟙_ C ⟶ (A ⊗ B) ⊗ (B' ⊗ A') :=
  ηA ≫ (ρ_ A).inv ▷ A' ≫ (A ◁ ηB) ▷ A' ≫ (α_ A B B').inv ▷ A' ≫ (α_ (A ⊗ B) B' A').hom

/-- The maximum of `A ⊗ B`: the maximum of `B` inside that of `A`. -/
def capNest {A A' B B' : C} (eA : A ⊗ A' ⟶ 𝟙_ C) (eB : B ⊗ B' ⟶ 𝟙_ C) :
    (A ⊗ B) ⊗ (B' ⊗ A') ⟶ 𝟙_ C :=
  (α_ (A ⊗ B) B' A').inv ≫ (α_ A B B').hom ▷ A' ≫ (A ◁ eB) ▷ A' ≫ (ρ_ A).hom ▷ A' ≫ eA

variable {X : C} [ExactPairing X X]

/-- The first two of three strands joined by a maximum and a minimum. -/
def band (X : C) [ExactPairing X X] : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) :=
  (α_ X X X).inv ≫ (ε_ X X ≫ η_ X X) ▷ X ≫ (α_ X X X).hom

/-- The last two of three strands joined by a maximum and a minimum. -/
def bandDual (X : C) [ExactPairing X X] : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X :=
  (α_ X X X).hom ≫ X ◁ (ε_ X X ≫ η_ X X) ≫ (α_ X X X).inv

/-- The band slides around three nested minima. -/
theorem cupNest_comp_band :
    cupNest (η_ X X) (cupNest (η_ X X) (η_ X X)) ≫ band X ▷ ((X ⊗ X) ⊗ X) =
      cupNest (η_ X X) (cupNest (η_ X X) (η_ X X)) ≫ (X ⊗ (X ⊗ X)) ◁ bandDual X := by
  have h₁ : X ◁ η_ X X ⊗≫ (X ⊗ X) ◁ η_ X X ▷ X ⊗≫ ε_ X X ▷ (X ⊗ X ⊗ X) =
      𝟙 (X ⊗ 𝟙_ C) ⊗≫ η_ X X ▷ X ⊗≫ 𝟙 (𝟙_ C ⊗ X ⊗ X ⊗ X) :=
    calc _ = X ◁ η_ X X ⊗≫ ((X ⊗ X) ◁ η_ X X ≫ ε_ X X ▷ (X ⊗ X)) ▷ X ⊗≫
          𝟙 (𝟙_ C ⊗ X ⊗ X ⊗ X) := by monoidal
      _ = (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ η_ X X ▷ X ⊗≫ 𝟙 (𝟙_ C ⊗ X ⊗ X ⊗ X) := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.coevaluation_evaluation'']
          monoidal
  have h₂ : η_ X X ▷ X ⊗≫ X ◁ η_ X X ▷ (X ⊗ X) ⊗≫ (X ⊗ X ⊗ X) ◁ ε_ X X =
      𝟙 (𝟙_ C ⊗ X) ⊗≫ X ◁ η_ X X ⊗≫ 𝟙 ((X ⊗ X ⊗ X) ⊗ 𝟙_ C) :=
    calc _ = η_ X X ▷ X ⊗≫ X ◁ (η_ X X ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ ε_ X X) ⊗≫
          𝟙 ((X ⊗ X ⊗ X) ⊗ 𝟙_ C) := by monoidal
      _ = (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫ X ◁ η_ X X ⊗≫ 𝟙 ((X ⊗ X ⊗ X) ⊗ 𝟙_ C) := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          monoidal
  simp only [cupNest, band, bandDual]
  calc _ = η_ X X ⊗≫ (X ◁ η_ X X ⊗≫ (X ⊗ X) ◁ η_ X X ▷ X ⊗≫ ε_ X X ▷ (X ⊗ X ⊗ X)) ▷ X ⊗≫
        η_ X X ▷ (X ⊗ X ⊗ X ⊗ X) ⊗≫ 𝟙 ((X ⊗ X ⊗ X) ⊗ (X ⊗ X) ⊗ X) := by monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ (𝟙_ C ◁ η_ X X ≫ η_ X X ▷ (X ⊗ X)) ⊗≫
        η_ X X ▷ (X ⊗ X ⊗ X ⊗ X) ⊗≫ 𝟙 ((X ⊗ X ⊗ X) ⊗ (X ⊗ X) ⊗ X) := by
        rw [h₁]
        monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ η_ X X ⊗≫ (𝟙_ C ◁ (𝟙 (X ⊗ X) ⊗≫ (X ⊗ X) ◁ η_ X X ⊗≫ 𝟙 (X ⊗ X ⊗ X ⊗ X)) ≫
        η_ X X ▷ (X ⊗ X ⊗ X ⊗ X)) ⊗≫ 𝟙 ((X ⊗ X ⊗ X) ⊗ (X ⊗ X) ⊗ X) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 (𝟙_ C) ⊗≫ (𝟙_ C ◁ η_ X X ≫ η_ X X ▷ (X ⊗ X)) ⊗≫ (X ⊗ X ⊗ X ⊗ X) ◁ η_ X X ⊗≫
        𝟙 ((X ⊗ X ⊗ X) ⊗ (X ⊗ X) ⊗ X) := by
        rw [whisker_exchange]
        monoidal
    _ = η_ X X ⊗≫ X ◁ (𝟙 (𝟙_ C ⊗ X) ⊗≫ X ◁ η_ X X ⊗≫ 𝟙 ((X ⊗ X ⊗ X) ⊗ 𝟙_ C)) ⊗≫
        (X ⊗ X ⊗ X ⊗ X) ◁ η_ X X ⊗≫ 𝟙 ((X ⊗ X ⊗ X) ⊗ (X ⊗ X) ⊗ X) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [← h₂]
        monoidal

/-- A closed strand beside another closed strand: both are closed together by nested arcs. -/
theorem closing_whiskerRight_closed {L M : C} (F : (L ⊗ X) ⊗ X ⟶ (M ⊗ X) ⊗ X) :
    (ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫ LoopTurn.closing F ▷ X ≫ (α_ M X X).hom ≫
        M ◁ ε_ X X ≫ (ρ_ M).hom =
      (ρ_ L).inv ≫ L ◁ cupNest (η_ X X) (η_ X X) ≫ (α_ L (X ⊗ X) (X ⊗ X)).inv ≫
        (((α_ L X X).inv ≫ F ≫ (α_ M X X).hom) ⊗ₘ 𝟙 (X ⊗ X)) ≫
        (α_ M (X ⊗ X) (X ⊗ X)).hom ≫ M ◁ capNest (ε_ X X) (ε_ X X) ≫ (ρ_ M).hom := by
  simp only [LoopTurn.closing, LoopTurn.bendAt, cupNest, capNest, tensorHom_id]
  monoidal

/-- The band sum with a parallel of the closed strand, with all strands closed by nested arcs. -/
theorem slidForm_closed {L M : C} (F : (L ⊗ X) ⊗ (X ⊗ X) ⟶ (M ⊗ X) ⊗ (X ⊗ X)) :
    (ρ_ L).inv ≫ L ◁ η_ X X ≫ (α_ L X X).inv ≫ LoopTurn.slidForm F ≫ (α_ M X X).hom ≫
        M ◁ ε_ X X ≫ (ρ_ M).hom =
      (ρ_ L).inv ≫ L ◁ cupNest (η_ X X) (cupNest (η_ X X) (η_ X X)) ≫
        (α_ L (X ⊗ (X ⊗ X)) ((X ⊗ X) ⊗ X)).inv ≫
        (((α_ L X (X ⊗ X)).inv ≫ F ≫ (α_ M X (X ⊗ X)).hom) ⊗ₘ bandDual X) ≫
        (α_ M (X ⊗ (X ⊗ X)) ((X ⊗ X) ⊗ X)).hom ≫
        M ◁ capNest (ε_ X X) (capNest (ε_ X X) (ε_ X X)) ≫ (ρ_ M).hom := by
  simp only [LoopTurn.slidForm, cupNest, capNest, tensorHom_def, bandDual,
    ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

section

variable [BraidedCategory C]

/-- A strand beside a closed component slides over it: both are cut there and pulled to the right
edge, where the slide is the band sum with a parallel of the closed strand. -/
theorem slide_of_pull {L M P₁ Q₁ P₂ Q₂ : C} (f₁ : L ⟶ (P₁ ⊗ (X ⊗ X)) ⊗ Q₁)
    (g₁ : (P₁ ⊗ (X ⊗ X)) ⊗ Q₁ ⟶ M) (f₂ : L ⟶ (P₂ ⊗ (X ⊗ (X ⊗ X))) ⊗ Q₂)
    (g₂ : (P₂ ⊗ (X ⊗ (X ⊗ X))) ⊗ Q₂ ⟶ M) (h₁ : X ⊗ X ⟶ X ⊗ X)
    (h₂ : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X))
    (e₁ : h₁ ≫ Curl.curl (cupNest (η_ X X) (η_ X X)) (capNest (ε_ X X) (ε_ X X)) = 𝟙 _)
    (e₂ : h₂ ≫ Curl.curl (cupNest (η_ X X) (cupNest (η_ X X) (η_ X X)))
      (capNest (ε_ X X) (capNest (ε_ X X) (ε_ X X))) = 𝟙 _)
    (hs : LoopTurn.closing ((α_ L X X).hom ≫ ((f₁ ▷ (X ⊗ X) ≫ exchange P₁ (X ⊗ X) Q₁ ≫
        g₁ ▷ (X ⊗ X)) ≫ M ◁ h₁) ≫ (α_ M X X).inv) ▷ X =
      LoopTurn.slidForm ((α_ L X (X ⊗ X)).hom ≫ ((f₂ ▷ (X ⊗ (X ⊗ X)) ≫
        exchange P₂ (X ⊗ (X ⊗ X)) Q₂ ≫ g₂ ▷ (X ⊗ (X ⊗ X))) ≫ M ◁ h₂) ≫
          (α_ M X (X ⊗ X)).inv)) :
    f₁ ≫ g₁ = f₂ ≫ (P₂ ◁ band X) ▷ Q₂ ≫ g₂ := by
  have h := closing_whiskerRight_closed ((α_ L X X).hom ≫ ((f₁ ▷ (X ⊗ X) ≫
    exchange P₁ (X ⊗ X) Q₁ ≫ g₁ ▷ (X ⊗ X)) ≫ M ◁ h₁) ≫ (α_ M X X).inv)
  rw [hs, slidForm_closed] at h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h
  have k₁ := pull_closed_tensorHom f₁ g₁ (cupNest (η_ X X) (η_ X X)) (capNest (ε_ X X) (ε_ X X))
    h₁ (𝟙 _) (𝟙 _) (by simp)
  have k₂ := pull_closed_tensorHom f₂ g₂ (cupNest (η_ X X) (cupNest (η_ X X) (η_ X X)))
    (capNest (ε_ X X) (capNest (ε_ X X) (ε_ X X))) h₂ (band X) (bandDual X) cupNest_comp_band
  rw [← Category.assoc h₁, e₁] at k₁
  rw [← Category.assoc h₂, e₂] at k₂
  simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
    Category.assoc] at k₁ k₂
  rw [← k₁, ← k₂, h]

end

end FurtherNotions.KirbyComponent
