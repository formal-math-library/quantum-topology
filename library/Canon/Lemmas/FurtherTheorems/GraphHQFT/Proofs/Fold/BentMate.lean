/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Center.InductionPairing
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Swap

/-!
# Mates of bent morphisms

## Main results

* `FurtherTheorems.GraphHQFT.rightMate_bent`, `FurtherTheorems.GraphHQFT.rightMate_summand_bent`: the mate
  of a morphism with a factor bent at its end.
* `FurtherTheorems.GraphHQFT.cell_covector_aux`, `FurtherTheorems.GraphHQFT.cell_vector_aux`: the morphism
  of four triangles around a strand, with one side bent away.
-/

open CategoryTheory MonoidalCategory TensorCat CenterInduction Pivotal

universe v u

namespace FurtherTheorems.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable (W W' P N Z Z' : C) [ExactPairing W W'] [ExactPairing P N] [ExactPairing Z Z']
  [ExactPairing Z' Z] (f : Z' ⊗ W ⟶ P ⊗ Z')

/-- The mate of a morphism with a factor bent at its end. -/
theorem rightMate_bent : rightMate (Z' ⊗ (W ⊗ Z)) ((Z' ⊗ W') ⊗ Z) P N
      ((α_ _ _ _).inv ≫ f ▷ Z ≫ (α_ _ _ _).hom ≫ P ◁ ε_ Z Z' ≫ (ρ_ _).hom) =
    (λ_ N).inv ≫ η_ Z' Z ▷ N ≫ (α_ _ _ _).hom ≫
      Z' ◁ rightMate (Z' ⊗ W) (W' ⊗ Z) (P ⊗ Z') (Z ⊗ N) f ≫ (α_ _ _ _).inv := by
  rw [rightMate_comp (Y' := Z' ⊗ (W' ⊗ Z)), rightMate_comp (Y' := Z' ⊗ (Z ⊗ N)),
    rightMate_comp (Y' := (Z' ⊗ Z) ⊗ N), rightMate_comp (Y' := 𝟙_ C ⊗ N),
    rightMate_associator_inv, rightMate_whiskerRight, rightMate_associator_hom,
    rightMate_whiskerLeft, rightMate_rightUnitor_hom, CanonicalAlgebra.rightMate_evaluation']
  simp only [Category.assoc]

theorem rightMate_exactPairingCongrRight {X X' X'' Y Y' : C} [ExactPairing X X']
    [ExactPairing Y Y'] (i : X'' ≅ X') (f : X ⟶ Y) :
    letI : ExactPairing X X'' := exactPairingCongrRight i
    rightMate X X'' Y Y' f = rightMate X X' Y Y' f ≫ i.inv := by
  let p : ExactPairing X X'' := exactPairingCongrRight i
  have h : i.inv = @rightMate _ _ _ X X'' X X' p _ (𝟙 X) := by
    apply eq_rightMate_of_evaluation
    change i.inv ▷ X ≫ i.hom ▷ X ≫ _ = _
    simp
  calc _ = @rightMate _ _ _ X X'' Y Y' p _ (𝟙 X ≫ f) := by rw [Category.id_comp]
    _ = _ := by rw [rightMate_comp (Y' := X'), ← h]

/-- The mate of a morphism with a factor bent at its end, for the nested pairing. -/
theorem rightMate_summand_bent :
    letI := summandPairing W W' Z Z'
    rightMate (Z' ⊗ W ⊗ Z) (Z' ⊗ W' ⊗ Z) P N
        ((α_ _ _ _).inv ≫ f ▷ Z ≫ (α_ _ _ _).hom ≫ P ◁ ε_ Z Z' ≫ (ρ_ _).hom) =
      (λ_ N).inv ≫ η_ Z' Z ▷ N ≫ (α_ _ _ _).hom ≫
        Z' ◁ rightMate (Z' ⊗ W) (W' ⊗ Z) (P ⊗ Z') (Z ⊗ N) f := by
  refine (rightMate_exactPairingCongrRight (α_ Z' W' Z).symm _).trans ?_
  rw [rightMate_bent]
  simp

end Bend

section Cell

variable {A c d h l l' n p q s t : C} (c' : C)

/-- The covector of a cell behind a strand at its cut. -/
theorem cell_covector_aux [ExactPairing c' c] (b₃ : s ⟶ A ⊗ c) (b₂ : c ⟶ l ⊗ d)
    (b₁ : A ⊗ h ⟶ p) (b₀ : p ⊗ d ⟶ t) (K : c ⊗ n ⟶ q ⊗ c) (y : q ⟶ h ⊗ l') (e : l' ⊗ l ⟶ 𝟙_ C) :
    s ◁ ((λ_ n).inv ≫ η_ c' c ▷ n ≫ (α_ _ _ _).hom ≫ c' ◁ (K ≫ y ▷ c)) ⊗≫
        (((b₃ ▷ c' ≫ (α_ _ _ _).hom ≫ A ◁ ε_ c' c ≫ (ρ_ _).hom) ▷ h ≫ b₁) ⊗ₘ
          (l' ◁ b₂ ≫ (α_ _ _ _).inv ≫ e ▷ d ≫ (λ_ d).hom)) ≫ b₀ =
      b₃ ▷ n ⊗≫ A ◁ (K ≫ q ◁ b₂ ≫ (α_ _ _ _).inv ≫
        ((y ▷ l ≫ (α_ _ _ _).hom ≫ h ◁ e ≫ (ρ_ h).hom) ▷ d)) ≫ (α_ _ _ _).inv ≫ b₁ ▷ d ≫ b₀ := by
  calc _ = 𝟙 _ ⊗≫ s ◁ η_ c' c ▷ n ⊗≫ ((s ⊗ c') ◁ (K ≫ y ▷ c) ≫
        (b₃ ▷ c' ⊗≫ A ◁ ε_ c' c ⊗≫ 𝟙 A) ▷ ((h ⊗ l') ⊗ c)) ⊗≫
        (b₁ ▷ (l' ⊗ c) ≫ p ◁ (l' ◁ b₂ ⊗≫ e ▷ d ⊗≫ 𝟙 d)) ⊗≫ b₀ := by
        rw [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (s ◁ η_ c' c ≫ b₃ ▷ (c' ⊗ c)) ▷ n ⊗≫ A ◁ (ε_ c' c ▷ c) ▷ n ⊗≫ A ◁ (K ≫ y ▷ c) ⊗≫
        ((A ⊗ h) ◁ (l' ◁ b₂ ⊗≫ e ▷ d ⊗≫ 𝟙 d) ≫ b₁ ▷ d) ⊗≫ b₀ := by
        rw [whisker_exchange, ← whisker_exchange b₁]
        monoidal
    _ = 𝟙 _ ⊗≫ b₃ ▷ n ⊗≫ A ◁ (c ◁ η_ c' c ⊗≫ ε_ c' c ▷ c) ▷ n ⊗≫ A ◁ (K ≫ y ▷ c) ⊗≫
        ((A ⊗ h) ◁ (l' ◁ b₂ ⊗≫ e ▷ d ⊗≫ 𝟙 d) ≫ b₁ ▷ d) ⊗≫ b₀ := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ b₃ ▷ n ⊗≫ A ◁ (K ⊗≫ (y ▷ c ≫ (h ⊗ l') ◁ b₂) ⊗≫ h ◁ e ▷ d ⊗≫ 𝟙 (h ⊗ d)) ⊗≫
        b₁ ▷ d ⊗≫ b₀ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- The vector of a cell in front of a strand at its cut. -/
theorem cell_vector_aux [ExactPairing c c'] (b₀ : t ⟶ p ⊗ d) (b₁ : p ⟶ A ⊗ h) (b₂ : l ⊗ d ⟶ c)
    (b₃ : A ⊗ c ⟶ s) (y : h ⊗ l' ⟶ q) (K : q ⊗ c ⟶ c ⊗ n) (e : 𝟙_ C ⟶ l' ⊗ l) :
    ((b₀ ≫ ((b₁ ≫ (((ρ_ A).inv ≫ A ◁ η_ c c' ≫ (α_ _ _ _).inv ≫ b₃ ▷ c') ⊗ₘ 𝟙 h)) ⊗ₘ
        ((λ_ d).inv ≫ e ▷ d ≫ (α_ _ _ _).hom ≫ l' ◁ b₂))) ⊗≫ 𝟙 (s ⊗ c' ⊗ (h ⊗ l') ⊗ c)) ≫
      s ◁ (c' ◁ (y ▷ c ≫ K) ≫ (α_ _ _ _).inv ≫ ε_ c c' ▷ n ≫ (λ_ n).hom) =
      b₀ ≫ b₁ ▷ d ≫ (α_ _ _ _).hom ≫ A ◁ (((ρ_ h).inv ≫ h ◁ e ≫ (α_ _ _ _).inv ≫ y ▷ l) ▷ d ≫
        (α_ _ _ _).hom ≫ q ◁ b₂ ≫ K) ≫ (α_ _ _ _).inv ≫ b₃ ▷ n := by
  rw [MonoidalCategory.tensorHom_def, tensorHom_id]
  calc _ = b₀ ≫ b₁ ▷ d ⊗≫ A ◁ η_ c c' ▷ (h ⊗ d) ⊗≫ (b₃ ▷ (c' ⊗ (h ⊗ d)) ≫
        s ◁ (c' ◁ (𝟙 (h ⊗ d) ⊗≫ h ◁ e ▷ d ⊗≫ (h ⊗ l') ◁ b₂ ≫ y ▷ c ≫ K) ⊗≫ ε_ c c' ▷ n)) ⊗≫
          𝟙 _ := by
        monoidal
    _ = b₀ ≫ b₁ ▷ d ⊗≫ A ◁ (η_ c c' ▷ (h ⊗ d) ≫ (c ⊗ c') ◁ (𝟙 (h ⊗ d) ⊗≫ h ◁ e ▷ d ⊗≫
        (h ⊗ l') ◁ b₂ ≫ y ▷ c ≫ K)) ⊗≫ A ◁ c ◁ ε_ c c' ▷ n ⊗≫ b₃ ▷ n := by
        rw [← whisker_exchange]
        monoidal
    _ = b₀ ≫ b₁ ▷ d ⊗≫ A ◁ (𝟙 (h ⊗ d) ⊗≫ h ◁ e ▷ d ⊗≫
        (h ⊗ l') ◁ b₂ ≫ y ▷ c ≫ K) ⊗≫ A ◁ (η_ c c' ▷ c ⊗≫ c ◁ ε_ c c') ▷ n ⊗≫ b₃ ▷ n := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'', whisker_exchange_assoc]
        monoidal

end Cell

end FurtherTheorems.GraphHQFT
