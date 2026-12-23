/-
Naturality of the inverse associativity transformations of module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.EndAssociatorNat
import Canon.Lemmas.FurtherTheory.Bicategory.ComparisonPasting

/-!
# Naturality of the inverse associativity transformations

For module 2-functors `E`, `F`, `G` the module transformation `assocTransformationInv E F G` goes
from `E.comp (F.comp G)` to `(E.comp F).comp G`. It is natural in `F` and in `G`.

* `HigherFusion.ModuleTwoFunctor.prePostInvIso`: naturality in the middle functor.
* `HigherFusion.ModuleTwoFunctor.prePreInvIso`: naturality in the last functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}

/-- Comparisons that agree along isomorphisms agree along their inverses. -/
theorem core_bracketingInv {o₀ o₁ p₀ p₁ : Q} {χ χ' : o₀ ⟶ o₁} {χ₁ χ₁' : p₀ ⟶ p₁} {T₁ : o₁ ⟶ p₁}
    {T₀ : o₀ ⟶ p₀} (e : χ ≅ χ') (e₁ : χ₁ ≅ χ₁') {κ : χ ≫ T₁ ⟶ T₀ ≫ χ₁} {κ' : χ' ≫ T₁ ⟶ T₀ ≫ χ₁'}
    (h : κ ≫ T₀ ◁ e₁.hom = e.hom ▷ T₁ ≫ κ') : κ' ≫ T₀ ◁ e₁.symm.hom = e.symm.hom ▷ T₁ ≫ κ := by
  rw [← cancel_epi (e.hom ▷ T₁), ← reassoc_of% h]
  simp

/-- The inverse associativity transformations are natural in the middle functor. -/
def prePostInvIso (E : ModuleTwoFunctor A B) {F F' : ModuleTwoFunctor B D} (τ : F ⟶ F')
    (G : ModuleTwoFunctor D R) :
    preTransformation E (postTransformation τ G) ≫
        (assocTransformationInv E F' G : E.comp (F'.comp G) ⟶ (E.comp F').comp G) ≅
      (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) ≫
        postTransformation (preTransformation E τ) G :=
  isoMk (Pseudofunctor.StrongTrans.isoMk
    (fun a => ρ_ (G.map (τ.trans.app (E.obj a))) ≪≫ (λ_ _).symm) fun {a b} f => by
      have h := ChangeComparison.idNat_natural (G.toPseudofunctor.mapSquare
        (τ.trans.naturality (E.map f)))
      have e₁ := naturality_comp_eq_pasteNat (preTransformation E (postTransformation τ G)).trans
        (assocTransformationInv E F' G).trans f
      have e₂ := naturality_comp_eq_pasteNat (assocTransformationInv E F G).trans
        (postTransformation (preTransformation E τ) G).trans f
      exact aux2_congr (congrArg Iso.hom e₁.symm) (congrArg Iso.hom e₂.symm) h) fun c m => by
    rw [comp_comparison_hom, comp_comparison_hom]
    exact ChangeComparison.core_natural (preComparison E (τ.postWhisker G) c m)
      (postComparison (Transformation.preWhisker E τ) G c m) (assocχIso E F G c m).symm
      (assocχIso E F' G c m).symm (R.actIdIso c _) (R.actIdIso c _) _ _
      (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)) _ _
      (R.toActionData.mergeRight_id_left c _) (R.toActionData.mergeRight_id_right c _)
      (R.toActionData.map₂_comp_inv_actHomIso c (ρ_ _).hom (λ_ _))
      (core_bracketingInv _ _ (prePostComparison_bracketing E τ G c m))

/-- The inverse associativity transformations are natural in the last functor. -/
def prePreInvIso (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    {G G' : ModuleTwoFunctor D R} (υ : G ⟶ G') :
    preTransformation E (preTransformation F υ) ≫
        (assocTransformationInv E F G' : E.comp (F.comp G') ⟶ (E.comp F).comp G') ≅
      (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) ≫
        preTransformation (E.comp F) υ :=
  isoMk (Pseudofunctor.StrongTrans.isoMk
    (fun a => ρ_ (υ.trans.app (F.obj (E.obj a))) ≪≫ (λ_ _).symm) fun {a b} f => by
      have h := ChangeComparison.idNat_natural (υ.trans.naturality (F.map (E.map f)))
      have e₁ := naturality_comp_eq_pasteNat (preTransformation E (preTransformation F υ)).trans
        (assocTransformationInv E F G').trans f
      have e₂ := naturality_comp_eq_pasteNat (assocTransformationInv E F G).trans
        (preTransformation (E.comp F) υ).trans f
      exact aux2_congr (congrArg Iso.hom e₁.symm) (congrArg Iso.hom e₂.symm) h) fun c m => by
    rw [comp_comparison_hom, comp_comparison_hom]
    exact ChangeComparison.core_natural (preComparison E (Transformation.preWhisker F υ) c m)
      (preComparison (E.comp F) υ c m) (assocχIso E F G c m).symm (assocχIso E F G' c m).symm
      (R.actIdIso c _) (R.actIdIso c _) _ _ (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)) _ _
      (R.toActionData.mergeRight_id_left c _) (R.toActionData.mergeRight_id_right c _)
      (R.toActionData.map₂_comp_inv_actHomIso c (ρ_ _).hom (λ_ _))
      (core_bracketingInv _ _ (preComparison_bracketing E F υ c m))

end HigherFusion.ModuleTwoFunctor

end
