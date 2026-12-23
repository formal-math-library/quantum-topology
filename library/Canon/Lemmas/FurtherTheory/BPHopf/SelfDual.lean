/-
Self-dual objects of a braided monoidal category, their curls and nested evaluations.
-/
import Canon.Lemmas.Pivotal.FullTwist

/-!
# Self-dual objects of a braided monoidal category

Let `X` be an object that is its own dual by one pairing.  If an endomorphism `t` of `X`, followed
by the crossing and the evaluation, is the evaluation, then the two transposes of a morphism that
commutes with these endomorphisms agree, and the curl of the strand is `t` if `t` slides over the
evaluation.  The condition passes to tensor products, where the order of the nested evaluations is
reversed.

## Main definitions

* `SelfDual.nest f g`: the pairing `f` inside the pairing `g`.

## Main results

* `SelfDual.matesAgree_of_turn`: the two transposes agree.
* `SelfDual.curl_eq`: the curl of a strand.
* `SelfDual.monodromy_whiskerRight_braiding_nest`: nested evaluations.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace SelfDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Nest

variable {A A' B B' D D' : C}

/-- The pairing `f` inside the pairing `g`. -/
def nest (f : A' ⊗ A ⟶ 𝟙_ C) (g : B' ⊗ B ⟶ 𝟙_ C) : (B' ⊗ A') ⊗ (A ⊗ B) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ B' ◁ (f ▷ B) ⊗≫ g

/-- Nesting is associative. -/
theorem nest_nest (f : A' ⊗ A ⟶ 𝟙_ C) (g : B' ⊗ B ⟶ 𝟙_ C) (h : D' ⊗ D ⟶ 𝟙_ C) :
    nest f (nest g h) = ((α_ D' B' A').hom ⊗ₘ (α_ A B D).inv) ≫ nest (nest f g) h := by
  simp only [nest, tensorHom_def]
  monoidal

/-- The pairing of the unit object inside another pairing. -/
theorem nest_unit_left (g : B' ⊗ B ⟶ 𝟙_ C) :
    nest (ρ_ (𝟙_ C)).hom g = ((ρ_ B').hom ⊗ₘ (λ_ B).hom) ≫ g := by
  simp only [nest, tensorHom_def]
  monoidal

/-- A pairing inside that of the unit object. -/
theorem nest_unit_right (f : A' ⊗ A ⟶ 𝟙_ C) :
    nest f (ρ_ (𝟙_ C)).hom = ((λ_ A').hom ⊗ₘ (ρ_ A).hom) ≫ f := by
  simp only [nest, tensorHom_def]
  monoidal

/-- Equal pairings of equal objects have equal nestings. -/
theorem nest_heq {A₁ A₁' B₁ B₁' : C} (hA : A = A₁) (hA' : A' = A₁') (hB : B = B₁) (hB' : B' = B₁')
    {f : A' ⊗ A ⟶ 𝟙_ C} {f₁ : A₁' ⊗ A₁ ⟶ 𝟙_ C} {g : B' ⊗ B ⟶ 𝟙_ C} {g₁ : B₁' ⊗ B₁ ⟶ 𝟙_ C}
    (hf : f ≍ f₁) (hg : g ≍ g₁) : nest f g ≍ nest f₁ g₁ := by
  subst hA hA' hB hB'
  cases hf
  cases hg
  rfl

end Nest

variable [BraidedCategory C]

/-- The twisted crossing before nested evaluations nests the twisted crossings in the other
order. -/
theorem monodromy_whiskerRight_braiding_nest (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] (a : X ⟶ X) (b : Y ⟶ Y) :
    (Pivotal.monodromy X Y ≫ (a ⊗ₘ b)) ▷ (Y' ⊗ X') ≫ (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫
        nest (ε_ X X') (ε_ Y Y') =
      nest (b ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y') (a ▷ X' ≫ (β_ X X').hom ≫ ε_ X X') := by
  have hcomm : Pivotal.monodromy X Y ≫ (a ⊗ₘ b) = (a ⊗ₘ b) ≫ Pivotal.monodromy X Y := by
    rw [tensorHom_def, Category.assoc, Pivotal.monodromy_naturality_right, ← Category.assoc,
      ← Category.assoc, Pivotal.monodromy_naturality_left]
  calc _ = (a ⊗ₘ b) ▷ (Y' ⊗ X') ≫ Pivotal.swapEvaluationTensor X X' Y Y' := by
        rw [hcomm, comp_whiskerRight_assoc,
          ← Pivotal.monodromy_comp_braiding_comp_tensor_evaluation, ExactPairing.tensor_evaluation,
          nest]
    _ = 𝟙 _ ⊗≫ (a ▷ ((Y ⊗ Y') ⊗ X') ≫ X ◁ ((b ▷ Y' ≫ Pivotal.swapEvaluation Y Y') ▷ X')) ⊗≫
          Pivotal.swapEvaluation X X' := by
        rw [Pivotal.swapEvaluationTensor, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((b ▷ Y' ≫ Pivotal.swapEvaluation Y Y') ▷ X') ⊗≫
          (a ▷ X' ≫ Pivotal.swapEvaluation X X') := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by rw [nest, Pivotal.swapEvaluation, Pivotal.swapEvaluation]

/-- Equal pairings with equal objects have equal twisted crossings. -/
theorem turn_heq {X X₁ X₂ : C} (h : X₁ = X₂) (a : X ⟶ X) {f : X₁ ⊗ X ⟶ 𝟙_ C} {g : X₂ ⊗ X ⟶ 𝟙_ C}
    (hf : f ≍ g) : a ▷ X₁ ≫ (β_ X X₁).hom ≫ f ≍ a ▷ X₂ ≫ (β_ X X₂).hom ≫ g := by
  subst h
  cases hf
  rfl

variable {X Y : C} [ExactPairing X X] [ExactPairing Y Y]

/-- The two transposes of a morphism between self-dual objects agree. -/
theorem matesAgree_of_turn {t : X ⟶ X} {s : Y ⟶ Y} (ht : t ▷ X ≫ (β_ X X).hom ≫ ε_ X X = ε_ X X)
    (hs : s ▷ Y ≫ (β_ Y Y).hom ≫ ε_ Y Y = ε_ Y Y) {f : X ⟶ Y} (hf : f ≫ s = t ≫ f) :
    Pivotal.MatesAgree X X Y Y f := by
  apply Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := X) (X' := X)
  rw [Pivotal.leftMate_evaluation X X Y Y f]
  calc X ◁ Pivotal.rightMate X X Y Y f ≫ ε_ X X
    _ = t ▷ Y ≫ (X ◁ Pivotal.rightMate X X Y Y f ≫ (β_ X X).hom) ≫ ε_ X X := by
        rw [Category.assoc, ← whisker_exchange_assoc, ht]
    _ = t ▷ Y ≫ (β_ X Y).hom ≫ Pivotal.rightMate X X Y Y f ▷ X ≫ ε_ X X := by
        rw [BraidedCategory.braiding_naturality_right, Category.assoc]
    _ = (t ≫ f) ▷ Y ≫ (β_ Y Y).hom ≫ ε_ Y Y := by
        rw [Pivotal.rightMate_evaluation X X Y Y f]
        simp
    _ = f ▷ Y ≫ ε_ Y Y := by rw [← hf, comp_whiskerRight_assoc, hs]

/-- The curl of a self-dual strand, from the inverse crossing before the evaluation. -/
theorem curl_eq {t : X ⟶ X} (ht : (β_ X X).inv ≫ ε_ X X = t ▷ X ≫ ε_ X X) :
    (λ_ X).inv ≫ η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
      ε_ X X ▷ X ≫ (λ_ X).hom = t := by
  calc _ = 𝟙 _ ⊗≫ η_ X X ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (𝟙 (X ⊗ X) ≫ ε_ X X) ▷ X ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X ▷ X ≫ (β_ (X ⊗ X) X).hom) ⊗≫ ((β_ X X).inv ≫ ε_ X X) ▷ X ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom, ← (β_ X X).hom_inv_id]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ X X ≫ (α_ X X X).inv ≫ t ▷ X ▷ X) ≫ ε_ X X ▷ X ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, ht]
        monoidal
    _ = t ⊗≫ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ 𝟙 _ := by
        rw [← associator_inv_naturality_left, whisker_exchange_assoc]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

end SelfDual
