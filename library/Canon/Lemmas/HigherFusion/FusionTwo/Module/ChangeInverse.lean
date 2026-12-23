import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationCoherence

/-!
# Changed comparisons and their inverses

Changing a comparison along an isomorphism and then along its inverse is the identity comparison.

## Main results

* `HigherFusion.ChangeComparison.core_cancel`: the equation over plain cells.
* `HigherFusion.ChangeComparison.idNat_unit`: two identity squares paste to one.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory

namespace HigherFusion.ChangeComparison

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o₀ o₁ : Q}

/-- The equation of a module modification for the unit of a change of comparison and its
inverse. -/
theorem core_cancel {χ χ' : o₀ ⟶ o₁} {J R : o₀ ⟶ o₀} (e : χ ≅ χ') (ι : J ≅ 𝟙 o₀) (m : J ≫ J ⟶ R)
    (u : R ⟶ J) (w : J ⟶ R) (hu : ι.inv ▷ J ≫ m ≫ u = (λ_ J).hom)
    (hw' : u ≫ w = 𝟙 R) :
    χ ◁ (λ_ (𝟙 o₁)).inv ≫
        (pasteNat (whiskerRightIso e (𝟙 o₁) ≪≫
            (ρ_ χ' ≪≫ (λ_ χ').symm ≪≫ whiskerRightIso ι.symm χ'))
          (whiskerRightIso e.symm (𝟙 o₁) ≪≫
            (ρ_ χ ≪≫ (λ_ χ).symm ≪≫ whiskerRightIso ι.symm χ))).hom ≫ m ▷ χ =
      (ρ_ χ ≪≫ (λ_ χ).symm ≪≫ whiskerRightIso ι.symm χ).hom ≫ w ▷ χ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hm : ι.inv ▷ J ≫ m = (λ_ J).hom ≫ w := by
    rw [← hu, Category.assoc, Category.assoc, hw', Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ e.hom ⊗≫ (ι.inv ▷ χ' ≫ J ◁ e.inv) ⊗≫ J ◁ ι.inv ▷ χ ⊗≫ m ▷ χ := by bicategory
    _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ⊗≫ (ι.inv ▷ 𝟙 o₀ ≫ J ◁ ι.inv) ▷ χ ⊗≫ m ▷ χ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ι.inv ▷ χ ⊗≫ (ι.inv ▷ J ≫ m) ▷ χ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by
      rw [hm]; bicategory

/-- Two identity squares paste to one. -/
theorem idNat_unit {a b : Q} (f : a ⟶ b) :
    f ◁ (λ_ (𝟙 b)).symm.hom ≫ (pasteNat (idNat f) (idNat f)).hom =
      (idNat f).hom ≫ (λ_ (𝟙 a)).symm.hom ▷ f := by
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

end HigherFusion.ChangeComparison
