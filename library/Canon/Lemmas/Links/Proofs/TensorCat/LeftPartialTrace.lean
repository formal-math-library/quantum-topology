import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Other.Proofs.Category.PartialTrace

/-!
# Left partial traces in pivotal and in ribbon categories

`Canon.leftPartialTrace` closes up the first tensor factor of a morphism of a pivotal category, and
`ModifiedTrace.leftPartialTrace` that of a morphism of a braided category with a twist `θ`. On a
braided category every pivotal structure is a twist followed by the Drinfeld morphism. The two
partial traces agree in every ribbon category. They agree for a pivotal structure on a braided
category only if its twist makes the category ribbon.

## Main results

* `Published.Links.LeftPartialTrace.leftPartialTrace_eq`: the partial traces of a ribbon category.
* `Published.Links.LeftPartialTrace.forall_leftPartialTrace_eq_iff`: the pivotal structures on a
  braided category for which the partial traces agree.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.LeftPartialTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism `W ⟶ W ⊗ Wᘁ ⊗ W` made with the coevaluation of `W` has as its left partial trace
the coevaluation that closes up the loop. -/
theorem close_coevaluation (W : C) (c : 𝟙_ C ⟶ Wᘁ ⊗ W) :
    (λ_ (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫ (α_ Wᘁ W (𝟙_ C)).hom ≫
        Wᘁ ◁ ((ρ_ W).hom ≫ (λ_ W).inv ≫ η_ W Wᘁ ▷ W ≫ (α_ W Wᘁ W).hom) ≫
        (α_ Wᘁ W (Wᘁ ⊗ W)).inv ≫ ε_ W Wᘁ ▷ (Wᘁ ⊗ W) ≫ (λ_ (Wᘁ ⊗ W)).hom = c := by
  calc
    _ = 𝟙 _ ⊗≫ c ⊗≫ (Wᘁ ◁ η_ W Wᘁ ⊗≫ ε_ W Wᘁ ▷ Wᘁ) ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = c := by monoidal

variable [BraidedCategory C]

/-- Let `θ` be the twist of a pivotal structure on a braided category. The coevaluation that the
pivotal structure gives is the one of the pairing twisted by `θ`. -/
theorem pivotalCoevaluation_eq (P : Canon.PivotalCategory C) {θ : 𝟭 C ≅ 𝟭 C} {W : C}
    (hθ : (P.pivotalIso W).hom = θ.hom.app W ≫ drinfeldMorphism W) :
    Canon.pivotalCoevaluation W =
      @ExactPairing.coevaluation C _ _ Wᘁ W (twistedPairing θ W) :=
  coevaluation_comp_whiskerLeft_inv_of_hom_eq θ (P.pivotalIso W) hθ

/-- **`Canon.leftPartialTrace` agrees with `ModifiedTrace.leftPartialTrace` in ribbon categories.**
For a ribbon structure `θ` and its pivotal structure, every morphism has the same left partial
trace. -/
theorem leftPartialTrace_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (W : C) {X Y : C}
    (f : W ⊗ X ⟶ W ⊗ Y) :
    letI := toOtherRibbonCategory θ hθ
    Canon.leftPartialTrace W f = ModifiedTrace.leftPartialTrace θ W f := by
  let _ := toOtherRibbonCategory θ hθ
  rw [Canon.leftPartialTrace, pivotalCoevaluation_eq (θ := θ) _ rfl,
    ← ModifiedTrace.twistedCoevaluation_eq_coevaluation hθ, ModifiedTrace.leftPartialTrace]

/-- If the coevaluation of the pairing twisted by `θ` is the coevaluation followed by the braiding
and `θ`, for every object, then the twist `θ` is a ribbon structure. -/
theorem isRibbon_of_coevaluation_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (h : ∀ W : C, @ExactPairing.coevaluation C _ _ Wᘁ W (twistedPairing θ W) =
      ModifiedTrace.twistedCoevaluation θ W) : IsRibbon θ := by
  refine ⟨hθ, fun W => ?_⟩
  have h₁ : η_ W Wᘁ ≫ θ.hom.app W ▷ Wᘁ ≫ θ.hom.app W ▷ Wᘁ ≫ (β_ W Wᘁ).hom ≫ (β_ Wᘁ W).hom =
      η_ W Wᘁ := by
    have e : ((η_ W Wᘁ ≫ (β_ Wᘁ W).inv) ≫ Wᘁ ◁ θ.inv.app W) ≫ Wᘁ ◁ θ.hom.app W ≫
        (β_ Wᘁ W).hom = (η_ W Wᘁ ≫ (β_ W Wᘁ).hom ≫ Wᘁ ◁ θ.hom.app W) ≫ Wᘁ ◁ θ.hom.app W ≫
          (β_ Wᘁ W).hom := congrArg (· ≫ Wᘁ ◁ θ.hom.app W ≫ (β_ Wᘁ W).hom) (h W)
    simpa [← whiskerLeft_comp_assoc] using e.symm
  have h₂ : η_ W Wᘁ ≫ (θ.hom.app W ⊗ₘ θ.hom.app Wᘁ) ≫ (β_ W Wᘁ).hom ≫ (β_ Wᘁ W).hom =
      η_ W Wᘁ := by
    simpa [Pivotal.monodromy] using ModifiedTrace.coevaluation_comp_monodromy_comp_twist hθ W
  have h₃ : η_ W Wᘁ ≫ W ◁ θ.hom.app Wᘁ = η_ W Wᘁ ≫ θ.hom.app W ▷ Wᘁ := by
    rw [← cancel_mono (θ.hom.app W ▷ Wᘁ ≫ (β_ W Wᘁ).hom ≫ (β_ Wᘁ W).hom)]
    simpa [tensorHom_def'] using h₂.trans h₁.symm
  have h₄ : η_ W Wᘁ ≫ W ◁ (rightAdjointMate (X := W) (Y := W) (θ.hom.app W)) =
      η_ W Wᘁ ≫ W ◁ θ.hom.app Wᘁ :=
    (coevaluation_comp_rightAdjointMate (X := W) (Y := W) (θ.hom.app W)).trans h₃.symm
  have h₅ := congrArg (tensorLeftHomEquiv (𝟙_ C) W Wᘁ Wᘁ).symm h₄
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h₅
  exact (cancel_epi _).1 h₅

/-- **The pivotal structures for which the left partial traces agree.** Let `P` be a pivotal
structure on a braided category, and `θ` the twist that it determines. The two left partial traces
of every morphism agree exactly when `θ` is a ribbon structure. -/
theorem forall_leftPartialTrace_eq_iff (P : Canon.PivotalCategory C) :
    (∀ (W X Y : C) (f : W ⊗ X ⟶ W ⊗ Y), Canon.leftPartialTrace W f =
        ModifiedTrace.leftPartialTrace (pivotalTwist C P.pivotalIso P.pivotalIso_naturality) W f) ↔
      IsRibbon (pivotalTwist C P.pivotalIso P.pivotalIso_naturality) := by
  let _ : PivotalCategoryB C :=
    ⟨P.pivotalIso, P.pivotalIso_naturality, P.pivotalIso_tensor⟩
  have hP (W : C) := (pivotalTwist_hom_app_comp_drinfeldMorphism C W).symm
  refine ⟨fun h => isRibbon_of_coevaluation_eq (isTwist_pivotalTwist C) fun W => ?_,
    fun h W X Y f => ?_⟩
  · rw [← pivotalCoevaluation_eq P (hP W), ← close_coevaluation W (Canon.pivotalCoevaluation W)]
    refine (h W _ _ _).trans (close_coevaluation W _)
  · rw [Canon.leftPartialTrace, pivotalCoevaluation_eq P (hP W),
      ← ModifiedTrace.twistedCoevaluation_eq_coevaluation h, ModifiedTrace.leftPartialTrace]

end Published.Links.LeftPartialTrace
