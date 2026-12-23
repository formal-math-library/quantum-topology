import Canon.Lemmas.CategoryTheory.TwoSidedDual
import Canon.Lemmas.Pivotal.BraidedMate

/-!
# Balanced structure morphisms of two-sided duals

Let `W` be a two-sided dual of `Z`.  Then the coevaluation `𝟙 ⟶ Z ⊗ W`, the evaluation
`Z ⊗ W ⟶ 𝟙`, and in a braided category the braidings, are balanced for the tensor products of the
duals.  So are the associators and the unitors.

## Main results

* `Published3.Links.TwoSided.balanced_coevaluation`,
  `Published3.Links.TwoSided.balanced_evaluation`: the coevaluation and the evaluation.
* `Published3.Links.TwoSided.balanced_braiding`: the braiding.
* `Published3.Links.TwoSided.balanced_associator`,
  `Published3.Links.TwoSided.balanced_rightUnitor`,
  `Published3.Links.TwoSided.balanced_leftUnitor`: the coherence isomorphisms.
* `Published3.Links.TwoSided.balanced_inv`: inverses of balanced isomorphisms.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.TwoSided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit object as a two-sided dual of itself. -/
def unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C) where
  right := exactPairingUnit
  left := exactPairingUnit

/-- A two-sided dual, read from the side of the dual object. -/
def flipDual {Z W : C} (D : TwoSidedDualB Z W) : TwoSidedDualB W Z where
  right := D.left
  left := D.right

variable {Z W Z₁ W₁ Z₂ W₂ Z₃ W₃ : C} {D₁ : TwoSidedDualB Z₁ W₁} {D₂ : TwoSidedDualB Z₂ W₂}

/-- The inverse of an isomorphism that is balanced by an isomorphism is balanced by its inverse. -/
theorem balanced_inv {f : Z₁ ≅ Z₂} {g : W₂ ≅ W₁} (h : D₁.Balanced D₂ f.hom g.hom) :
    D₂.Balanced D₁ f.inv g.inv := by
  constructor
  · rw [← cancel_epi (W₁ ◁ f.hom), ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, whisker_exchange_assoc, ← h.1,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  · rw [← cancel_epi (f.hom ▷ W₁), ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, ← whisker_exchange_assoc, h.2, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The associator is balanced for the two tensor products of three two-sided duals. -/
theorem balanced_associator (D₁ : TwoSidedDualB Z₁ W₁) (D₂ : TwoSidedDualB Z₂ W₂)
    (D₃ : TwoSidedDualB Z₃ W₃) :
    ((D₁.tensor D₂).tensor D₃).Balanced (D₁.tensor (D₂.tensor D₃)) (α_ Z₁ Z₂ Z₃).hom
      (α_ W₃ W₂ W₁).hom := by
  constructor
  · simp only [TwoSidedDualB.tensor_right_evaluation']
    monoidal
  · simp only [TwoSidedDualB.tensor_left_evaluation']
    monoidal

/-- The right unitor is balanced for the tensor product with the unit object. -/
theorem balanced_rightUnitor (D : TwoSidedDualB Z W) :
    (D.tensor unitDual).Balanced D (ρ_ Z).hom (λ_ W).inv := by
  have h : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).right.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  have h' : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).left.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  constructor
  · rw [TwoSidedDualB.tensor_right_evaluation', h]
    monoidal
  · rw [TwoSidedDualB.tensor_left_evaluation', h']
    monoidal

/-- The left unitor is balanced for the tensor product with the unit object. -/
theorem balanced_leftUnitor (D : TwoSidedDualB Z W) :
    (unitDual.tensor D).Balanced D (λ_ Z).hom (ρ_ W).inv := by
  have h : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).right.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  have h' : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).left.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  constructor
  · rw [TwoSidedDualB.tensor_right_evaluation', h]
    monoidal
  · rw [TwoSidedDualB.tensor_left_evaluation', h']
    monoidal

/-- A strand bent by the coevaluation of the right pairing and closed by its evaluation inside the
evaluation of the left pairing: the right half. -/
theorem whiskerLeft_coevaluation_comp (D : TwoSidedDualB Z W) :
    (Z ⊗ W) ◁ D.right.coevaluation' ≫
        (𝟙 _ ⊗≫ Z ◁ (D.right.evaluation' ▷ W) ⊗≫ D.left.evaluation') =
      𝟙 _ ⊗≫ D.left.evaluation' := by
  have h : W ◁ D.right.coevaluation' ⊗≫ D.right.evaluation' ▷ W = (ρ_ W).hom ≫ (λ_ W).inv := by
    rw [← D.right.coevaluation_evaluation']
    monoidal
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ (W ◁ D.right.coevaluation' ⊗≫ D.right.evaluation' ▷ W) ⊗≫
          D.left.evaluation' := by
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- A strand bent by the coevaluation of the right pairing and closed by its evaluation inside the
evaluation of the left pairing: the left half. -/
theorem whiskerRight_coevaluation_comp (D : TwoSidedDualB Z W) :
    D.right.coevaluation' ▷ (Z ⊗ W) ≫
        (𝟙 _ ⊗≫ Z ◁ (D.right.evaluation' ▷ W) ⊗≫ D.left.evaluation') =
      𝟙 _ ⊗≫ D.left.evaluation' := by
  have h : D.right.coevaluation' ▷ Z ⊗≫ Z ◁ D.right.evaluation' = (λ_ Z).hom ≫ (ρ_ Z).inv := by
    rw [← D.right.evaluation_coevaluation']
    monoidal
  calc
    _ = 𝟙 _ ⊗≫ (D.right.coevaluation' ▷ Z ⊗≫ Z ◁ D.right.evaluation') ▷ W ⊗≫
          D.left.evaluation' := by
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- The coevaluation `𝟙 ⟶ Z ⊗ W` is balanced by the evaluation `Z ⊗ W ⟶ 𝟙`. -/
theorem balanced_coevaluation (D : TwoSidedDualB Z W) :
    unitDual.Balanced (D.tensor (flipDual D)) D.right.coevaluation' D.left.evaluation' := by
  have h : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).right.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  have h' : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).left.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  constructor
  · rw [TwoSidedDualB.tensor_right_evaluation', h]
    refine Eq.trans ?_ (whiskerLeft_coevaluation_comp D).symm
    monoidal
  · rw [TwoSidedDualB.tensor_left_evaluation', h']
    refine (whiskerRight_coevaluation_comp D).trans ?_
    monoidal

/-- The evaluation `Z ⊗ W ⟶ 𝟙` is balanced by the coevaluation `𝟙 ⟶ Z ⊗ W`. -/
theorem balanced_evaluation (D : TwoSidedDualB Z W) :
    (D.tensor (flipDual D)).Balanced unitDual D.left.evaluation' D.right.coevaluation' := by
  have h : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).right.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  have h' : (unitDual : TwoSidedDualB (𝟙_ C) (𝟙_ C)).left.evaluation' = (ρ_ (𝟙_ C)).hom := rfl
  constructor
  · rw [TwoSidedDualB.tensor_right_evaluation', h]
    refine (whiskerRight_coevaluation_comp D).trans ?_
    monoidal
  · rw [TwoSidedDualB.tensor_left_evaluation', h']
    refine Eq.trans ?_ (whiskerLeft_coevaluation_comp D).symm
    monoidal

/-- The braiding of two objects is balanced by the braiding of their duals. -/
theorem balanced_braiding [BraidedCategory C] (D₁ : TwoSidedDualB Z₁ W₁)
    (D₂ : TwoSidedDualB Z₂ W₂) :
    (D₁.tensor D₂).Balanced (D₂.tensor D₁) (β_ Z₁ Z₂).hom (β_ W₁ W₂).hom := by
  constructor
  · let _ := D₁.right
    let _ := D₂.right
    have h := Pivotal.rightMate_evaluation (Z₁ ⊗ Z₂) (W₂ ⊗ W₁) (Z₂ ⊗ Z₁) (W₁ ⊗ W₂) (β_ Z₁ Z₂).hom
    rw [Pivotal.rightMate_braiding] at h
    exact h
  · let _ := D₁.left
    let _ := D₂.left
    have h := Pivotal.rightMate_evaluation (W₁ ⊗ W₂) (Z₂ ⊗ Z₁) (W₂ ⊗ W₁) (Z₁ ⊗ Z₂) (β_ W₁ W₂).hom
    rw [Pivotal.rightMate_braiding] at h
    exact h

end Published3.Links.TwoSided
