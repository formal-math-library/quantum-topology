/-
Mates and coevaluations.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal

/-!
# Mates and coevaluations

* `CategoryTheory.ExactPairing.AreMates.coevaluation`: a morphism and its mate agree under the
  coevaluations.
-/

namespace CategoryTheory.ExactPairing.AreMates

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁]
  [ExactPairing X₂ Y₂]

/-- The coevaluation of `(X₁, Y₁)` before `f : X₁ ⟶ X₂` is the coevaluation of `(X₂, Y₂)` before the
mate `g : Y₂ ⟶ Y₁` of `f`. -/
theorem coevaluation {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    η_ X₁ Y₁ ≫ f ▷ Y₁ = η_ X₂ Y₂ ≫ X₂ ◁ g := by
  rw [h.ext (@areMates_leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g) rfl]
  exact @coevaluation_comp_leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g

end CategoryTheory.ExactPairing.AreMates
