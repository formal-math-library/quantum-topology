/-
The lift of the first vertex of a tetrahedron.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.Pivotal.Trace

/-!
# The lift of the first vertex

Closed on the left at the strand of the second vertex, the lift of the first vertex is the two
junctions below, the arc of the middle edge between the legs with the strands of the right leg
under the left one, the coupon of the tetrahedron, and the junction above on the first leg.

## Main results

* `LatticeConjectures.LocalModel.leftPartialTrace_lift₀`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace LatticeConjectures.LocalModel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X₁ X₁' X₂ X₂' X₃ a₀ a₁ a₁' a₂ a₂' a₃ a₃' : C}

omit [BraidedCategory C] in
/-- A junction bent down is bent back by the arc beside it. -/
theorem bendFirst_arc [ExactPairing X₂' X₂] {W : C} (f : a₁' ⟶ (X₂' ⊗ X₃) ⊗ a₁) :
    W ◁ bendFirst (P' := X₂) f =
      𝟙 _ ⊗≫ (W ⊗ X₂) ◁ f ⊗≫ W ◁ ε_ X₂' X₂ ▷ (X₃ ⊗ a₁) ⊗≫ 𝟙 _ := by
  dsimp only [bendFirst]
  monoidal

/-- An edge over a junction: the coupon comes before or after the passage. -/
theorem braiding_junction (f : a₁' ⟶ (X₂' ⊗ X₃) ⊗ a₁) :
    a₃ ◁ f ≫ (α_ _ _ _).inv ≫ (β_ a₃ (X₂' ⊗ X₃)).hom ▷ a₁ =
      (β_ a₃ a₁').hom ≫ f ▷ a₃ ≫ (α_ _ _ _).hom ≫ (X₂' ⊗ X₃) ◁ (β_ a₃ a₁).inv ≫
        (α_ _ _ _).inv := by
  rw [← braiding_naturality_right_assoc, braiding_tensor_right_hom a₃ (X₂' ⊗ X₃) a₁]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
    whiskerLeft_hom_inv_assoc]

/-- **The lift of the first vertex.** -/
theorem leftPartialTrace_lift₀ [ExactPairing X₁' X₁] [ExactPairing X₂' X₂] [ExactPairing X₁ X₁']
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₁' ⊗ X₂) ⊗ a₃) (f₁ : a₁' ⟶ (X₂' ⊗ X₃) ⊗ a₁)
    (g₂ : (X₁' ⊗ X₃) ⊗ a₂ ⟶ a₂') :
    Pivotal.leftPartialTrace X₁ X₁' (lift₀ u f₃ f₁ g₂) =
      (f₃ ⊗ₘ f₁) ≫ fuseThreeArc X₁' X₃ a₃ a₁ ≫ (X₁' ⊗ X₃) ◁ u ≫
        keepLeft (X₁' ⊗ X₃) a₂ a₀ ≫ (g₂ ⊗ₘ (λ_ a₀).hom) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁' ⊗≫
        (X₁' ⊗ X₂) ◁ (a₃ ◁ f₁ ≫ (α_ _ _ _).inv ≫ (β_ a₃ (X₂' ⊗ X₃)).hom ▷ a₁) ⊗≫
        X₁' ◁ ε_ X₂' X₂ ▷ (X₃ ⊗ a₃ ⊗ a₁) ⊗≫ (X₁' ⊗ X₃) ◁ u ⊗≫ g₂ ▷ a₀ ⊗≫ 𝟙 _ := by
      simp only [fuseThreeArc, keepLeft, tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁' ⊗≫ (X₁' ⊗ X₂) ◁ (β_ a₃ a₁').hom ⊗≫ (X₁' ⊗ X₂) ◁ f₁ ▷ a₃ ⊗≫
        ((X₁' ⊗ X₂) ◁ (X₂' ⊗ X₃) ◁ (β_ a₃ a₁).inv ⊗≫
          (X₁' ◁ ε_ X₂' X₂ ▷ X₃) ▷ (a₃ ⊗ a₁)) ⊗≫
        (X₁' ⊗ X₃) ◁ u ⊗≫ g₂ ▷ a₀ ⊗≫ 𝟙 _ := by
      rw [braiding_junction]
      monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁' ⊗≫ (X₁' ⊗ X₂) ◁ (β_ a₃ a₁').hom ⊗≫
        (X₁' ◁ bendFirst (P' := X₂) f₁) ▷ a₃ ⊗≫
        (X₁' ⊗ X₃) ◁ (β_ a₃ a₁).inv ⊗≫ (X₁' ⊗ X₃) ◁ u ⊗≫ g₂ ▷ a₀ ⊗≫ 𝟙 _ := by
      rw [bendFirst_arc]
      calc
        _ = 𝟙 _ ⊗≫ f₃ ▷ a₁' ⊗≫ (X₁' ⊗ X₂) ◁ (β_ a₃ a₁').hom ⊗≫ (X₁' ⊗ X₂) ◁ f₁ ▷ a₃ ⊗≫
            (((X₁' ⊗ X₂) ⊗ (X₂' ⊗ X₃)) ◁ (β_ a₃ a₁).inv ≫
              (𝟙 _ ⊗≫ X₁' ◁ ε_ X₂' X₂ ▷ X₃ ⊗≫ 𝟙 (X₁' ⊗ X₃)) ▷ (a₃ ⊗ a₁)) ⊗≫
            (X₁' ⊗ X₃) ◁ u ⊗≫ g₂ ▷ a₀ ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ f₃ ▷ a₁' ⊗≫
        (η_ X₁' X₁ ▷ X₁' ⊗≫ X₁' ◁ ε_ X₁' X₁) ▷ (X₂ ⊗ a₃ ⊗ a₁') ⊗≫
        (X₁' ⊗ X₂) ◁ (β_ a₃ a₁').hom ⊗≫ (X₁' ◁ bendFirst (P' := X₂) f₁) ▷ a₃ ⊗≫
        (X₁' ⊗ X₃) ◁ (β_ a₃ a₁).inv ⊗≫ (X₁' ⊗ X₃) ◁ u ⊗≫
        (X₁' ◁ η_ X₁ X₁' ⊗≫ ε_ X₁ X₁' ▷ X₁') ▷ (X₃ ⊗ a₂ ⊗ a₀) ⊗≫ g₂ ▷ a₀ ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f₃ ≫ η_ X₁' X₁ ▷ ((X₁' ⊗ X₂) ⊗ a₃)) ▷ a₁' ⊗≫
        X₁' ◁ ε_ X₁' X₁ ▷ (X₂ ⊗ a₃ ⊗ a₁') ⊗≫
        (X₁' ⊗ X₂) ◁ (β_ a₃ a₁').hom ⊗≫ (X₁' ◁ bendFirst (P' := X₂) f₁) ▷ a₃ ⊗≫
        (X₁' ⊗ X₃) ◁ (β_ a₃ a₁).inv ⊗≫ (X₁' ⊗ X₃) ◁ u ⊗≫
        X₁' ◁ η_ X₁ X₁' ▷ (X₃ ⊗ a₂ ⊗ a₀) ⊗≫
        (ε_ X₁ X₁' ▷ ((X₁' ⊗ X₃) ⊗ a₂) ≫ 𝟙_ C ◁ g₂) ▷ a₀ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [whisker_exchange (η_ X₁' X₁) f₃, ← whisker_exchange (ε_ X₁ X₁') g₂]
      dsimp only [Pivotal.leftPartialTrace, lift₀, bendFirst, bendFirstBack]
      monoidal

end LatticeConjectures.LocalModel
