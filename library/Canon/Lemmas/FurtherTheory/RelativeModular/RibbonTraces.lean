/-
The partial traces of the pivotal structure of a ribbon twist.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousTrace
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.TensorCat.TwistPivotal

/-!
# The partial traces of the pivotal structure of a ribbon twist

A ribbon category is pivotal through its twist, and its partial traces are those of this pivotal
structure. So a function on simple objects that is ambidextrous for the partial traces of the twist
is a pairwise ambidextrous family.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

universe w v u

namespace ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The right partial trace of a ribbon category is that of the pivotal structure of its twist. -/
theorem ptrRight_twistPivotal (h : IsRibbon θ) {V V' : C} (W : C) (f : V ⊗ W ⟶ V' ⊗ W) :
    @ptrRight C _ _ _ (twistPivotal θ h.1) W V V' f = rightPartialTrace θ W f := by
  let _ := twistPivotal θ h.1
  have he : (pivotalIso W).hom ▷ (Wᘁ : C) ≫ ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) = twistedEvaluation θ W :=
    calc
      _ = θ.hom.app W ▷ (Wᘁ : C) ≫ drinfeldMorphism W ▷ (Wᘁ : C) ≫
          ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) := by
        rw [← comp_whiskerRight_assoc]
        rfl
      _ = _ := by
        rw [drinfeldMorphism_whiskerRight_comp_evaluation]
        rfl
  dsimp only [ptrRight, Pivotal.rightPartialTrace, rightPartialTrace]
  rw [leftDualPairing_evaluation, he]

/-- The left partial trace of a ribbon category is that of the pivotal structure of its twist. -/
theorem ptrLeft_twistPivotal (h : IsRibbon θ) {V V' : C} (W : C) (f : W ⊗ V ⟶ W ⊗ V') :
    @ptrLeft C _ _ _ (twistPivotal θ h.1) W V V' f = leftPartialTrace θ W f := by
  let _ := twistPivotal θ h.1
  have he : twistedCoevaluation θ W =
      η_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ≫ (Wᘁ : C) ◁ (pivotalIso W).inv := by
    rw [twistedCoevaluation_eq_coevaluation h]
    exact (coevaluation_comp_whiskerLeft_inv_of_hom_eq θ (pivotalIso W) rfl).symm
  dsimp only [ptrLeft, Pivotal.leftPartialTrace, leftPartialTrace]
  rw [he, leftDualPairing_coevaluation]

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {A : ObjectProperty C} {d : C → k}

/-- The law of the modified dimension for the partial traces of a ribbon twist makes simple objects
a pairwise ambidextrous family for the pivotal structure of the twist. -/
theorem isPairwiseAmbidextrous_twistPivotal (h : IsRibbon θ) (hs : ∀ V, A V → IsSimple k V)
    (hA : ∀ V, A V → A (Vᘁ : C)) (hd : ∀ V, A V → d (Vᘁ : C) = d V)
    (ha : ∀ V W, A V → A W → ∀ (f : V ⊗ W ⟶ V ⊗ W) (a b : k),
      rightPartialTrace θ W f = a • 𝟙 V → leftPartialTrace θ V f = b • 𝟙 W → d V * a = d W * b) :
    letI := twistPivotal θ h.1
    IsPairwiseAmbidextrous k A d := by
  let _ := twistPivotal θ h.1
  refine ⟨fun {V} hV => hs V hV, fun {V} hV => hA V hV, fun {V} hV => hd V hV,
    fun {V W} hV hW f => ha V W hV hW f _ _ ?_ ?_⟩
  · rw [← ptrRight_twistPivotal h]
    exact ((hs V hV).endScalar_smul_id_eq _).symm
  · rw [← ptrLeft_twistPivotal h]
    exact ((hs W hW).endScalar_smul_id_eq _).symm

/-- A simple object with a modified dimension that is not zero is ambidextrous. -/
theorem isAmbidextrous_of_mul_eq_mul (h : IsRibbon θ) {V : C} (hV : IsSimple k V) {c : k}
    (hc : c ≠ 0)
    (ha : ∀ (f : V ⊗ V ⟶ V ⊗ V) (a b : k),
      rightPartialTrace θ V f = a • 𝟙 V → leftPartialTrace θ V f = b • 𝟙 V → c * a = c * b) :
    IsAmbidextrous k θ V := by
  refine ⟨h, hV, fun f => ?_⟩
  obtain ⟨a, haf⟩ := hV.2 (rightPartialTrace θ V f)
  obtain ⟨b, hbf⟩ := hV.2 (leftPartialTrace θ V f)
  rw [← haf, ← hbf, mul_left_cancel₀ hc (ha f a b haf.symm hbf.symm)]

end Linear

end ModifiedTrace
