/-
Mates along an exact pairing, with the unit object replaced by an isomorphic one.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Mates along an exact pairing

Let `x` have the left dual `d`, with coevaluation `η : 𝟙 ⟶ d ⊗ x` and evaluation
`ε : x ⊗ d ⟶ 𝟙`. Every pairing of `x` with another object is the evaluation after a unique
morphism to `d`. When the other object is isomorphic to the unit, a pairing is a morphism out of
`x`, and its mate is the coevaluation followed by that morphism.

* `FusionFieldTheory.existsUnique_whiskerLeft_comp_evaluation`: mates exist, each once.
* `FusionFieldTheory.whiskerLeft_coevaluation_comp_evaluation`: the mate of a morphism out of `x`.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory ExactPairing

variable {H : Type*} [Category H] [MonoidalCategory H] {x d : H} [ExactPairing d x]

/-- Every pairing `x ⊗ y ⟶ 𝟙` is the evaluation after exactly one morphism `y ⟶ d`. -/
theorem existsUnique_whiskerLeft_comp_evaluation {y : H} (f : x ⊗ y ⟶ 𝟙_ H) :
    ∃! g : y ⟶ d, x ◁ g ≫ ε_ d x = f := by
  have key : ∀ g : y ⟶ d,
      (tensorLeftHomEquiv y d x (𝟙_ H)).symm (g ≫ (ρ_ d).inv) = x ◁ g ≫ ε_ d x := fun g => by
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, whiskerLeft_comp,
      Category.assoc]
    monoidal
  refine ⟨(tensorLeftHomEquiv y d x (𝟙_ H)) f ≫ (ρ_ d).hom, ?_, fun g hg => ?_⟩
  · dsimp only
    rw [← key, Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]
  · rw [← hg, ← key, Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The coevaluation followed by `h : x ⟶ 𝟙` is the mate of `h`. -/
theorem whiskerLeft_coevaluation_comp_evaluation (h : x ⟶ 𝟙_ H) :
    x ◁ (η_ d x ≫ d ◁ h ≫ (ρ_ d).hom) ≫ ε_ d x = (ρ_ x).hom ≫ h := by
  calc x ◁ (η_ d x ≫ d ◁ h ≫ (ρ_ d).hom) ≫ ε_ d x
      = 𝟙 _ ⊗≫ x ◁ η_ d x ⊗≫ ((x ⊗ d) ◁ h ≫ ε_ d x ▷ 𝟙_ H) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (x ◁ η_ d x ⊗≫ ε_ d x ▷ x) ⊗≫ h ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = (ρ_ x).hom ≫ h := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end FusionFieldTheory
