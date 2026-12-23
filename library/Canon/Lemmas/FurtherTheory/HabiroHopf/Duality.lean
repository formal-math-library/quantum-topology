/-
The pairing of a Habiro Hopf algebra is a duality.
-/
import Canon.StatementNotions.HabiroHopf
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The pairing of a Habiro Hopf algebra is a duality

The copairing and the pairing of a Habiro Hopf algebra are a duality of the underlying object with
itself, so the copairing determines the pairing.

## Main definitions

* `StatementNotions.HabiroHopfObj.exactPairing A`: the duality.

## Main results

* `StatementNotions.pairing_unique`: the pairing inverse to a copairing is unique.
* `StatementNotions.HabiroHopfObj.braidingInv_copairing_pairing`: the crossed copairing and the
  crossed pairing are inverse to each other.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The pairing inverse to a copairing is unique. -/
theorem pairing_unique {w : 𝟙_ C ⟶ X ⊗ X} {p p' : X ⊗ X ⟶ 𝟙_ C}
    (h : (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X)
    (h' : (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p' ≫ (ρ_ X).hom = 𝟙 X) : p = p' := by
  calc p = X ◁ ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p' ≫ (ρ_ X).hom) ≫ p := by
        rw [h', whiskerLeft_id, Category.id_comp]
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ X ⊗≫ ((X ⊗ X) ◁ p' ≫ p ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ▷ X ≫ p' := by
        rw [whisker_exchange]
        monoidal
    _ = p' := by rw [h, id_whiskerRight, Category.id_comp]

namespace HabiroHopfObj

variable [BraidedCategory C] (A : HabiroHopfObj X)

/-- The copairing and the pairing are a duality of the underlying object with itself. -/
@[instance_reducible]
def exactPairing : ExactPairing X X where
  coevaluation' := A.copairing
  evaluation' := A.pairing
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ X).inv, ← cancel_mono (λ_ X).hom]
    simpa using A.pairing_copairing
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ X).inv, ← cancel_mono (ρ_ X).hom]
    simpa using A.copairing_pairing

/-- The crossed pairing is inverse to the copairing crossed in the other way. -/
theorem braidingInv_copairing_pairing :
    (λ_ X).inv ≫ (A.copairing ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom ≫
      X ◁ ((β_ X X).hom ≫ A.pairing) ≫ (ρ_ X).hom = 𝟙 X := by
  let := A.exactPairing
  have h : (A.copairing ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).hom ≫ A.pairing) =
      (λ_ X).hom ≫ (ρ_ X).inv :=
    (BraidedCategory.exactPairing_swap X X).evaluation_coevaluation'
  rw [reassoc_of% h]
  simp

end HabiroHopfObj

end StatementNotions
