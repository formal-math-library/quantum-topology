/-
Derivations of a tensor category whose evaluation is a retract of the acting category.
-/
import Canon.Lemmas.TensorCat.Dual.DerivationInner
import Canon.Lemmas.TensorCat.Dual.Evaluation

/-!
# An evaluation that is a module retract makes derivations inner

For a presentation `E` of `C ⊠ Cᵐᵒᵖ` the evaluation is the category `C` with
`(c ⊠ e) ⊙ₗ m = (c ⊗ m) ⊗ e`. If it is a retract of `E` as a left module category, a derivation
`d ⊠ 1` of `E` extends to it, and its values at `c ⊠ 1` and at `1 ⊠ c` on the unit object show
that `d` is inner.

* `HigherFusion.exists_unitEnd_eq_derivation_of_evaluation_retract`
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- If the evaluation of `C` is a retract of the category acting on it, every derivation of the
identity of `C` is inner. -/
theorem exists_unitEnd_eq_derivation_of_evaluation_retract {C E : FinTensorCat.{w, w, w + 1} k}
    (P : FinTensorCat.Product C C.mop E)
    (R : LeftModuleRetract E.carrier P.evaluation.carrier)
    (d : ∀ c : C.carrier, c ⟶ c)
    (hnat : ∀ {c c' : C.carrier} (f : c ⟶ c'), f ≫ d c' = d c ≫ f)
    (hd : ∀ x y : C.carrier, d (x ⊗ y) = d x ▷ y + x ◁ d y) :
    ∃ r : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier,
      ∀ c : C.carrier, d c = unitLeftMul r c - unitRightMul r c := by
  obtain ⟨δ, hnδ, hδ, hdδ⟩ := P.exists_leftDerivation d hnat hd
  obtain ⟨η, hnη, hη⟩ := R.exists_derivationOver δ hnδ hdδ
  let η' : ∀ x : C.carrier, x ⟶ x := fun x => η x
  have hnη' : ∀ {x y : C.carrier} (f : x ⟶ y), f ≫ η' y = η' x ≫ f := fun f => hnη f
  have key : ∀ (c m e : C.carrier),
      η' ((c ⊗ m) ⊗ e) = (d c ▷ m) ▷ e + (c ◁ η' m) ▷ e := by
    intro c m e
    let x : C.carrier × C.mop.carrier := (c, mop e)
    have hl := P.evaluationIso_naturality_left (Prod.mkHom (d c) (𝟙 (mop e)) : x ⟶ x) m
    have hr := P.evaluationIso_naturality_right x (m := m) (η m)
    apply (Iso.cancel_iso_hom_left (P.evaluationIso x m) _ _).1
    refine (hnη (P.evaluationIso x m).hom).trans ?_
    refine (congrArg (fun t => t ≫ (P.evaluationIso x m).hom) (hη (P.functor.obj x) m)).trans ?_
    refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm
    refine congrArg₂ _ ?_ hr
    refine (congrArg (fun t => MonoidalLeftAction.actionHomLeft (D := P.evaluation.carrier) t m ≫
      (P.evaluationIso x m).hom) (hδ c (mop e))).trans ?_
    exact hl.trans (congrArg _ (tensorHom_id _ _))
  have hd1 : d (𝟙_ C.carrier) = 0 := by
    have h := hnat (λ_ (𝟙_ C.carrier)).hom
    rw [hd, Preadditive.add_comp] at h
    have h₂ : 𝟙_ C.carrier ◁ d (𝟙_ C.carrier) ≫ (λ_ (𝟙_ C.carrier)).hom =
        (λ_ (𝟙_ C.carrier)).hom ≫ d (𝟙_ C.carrier) := leftUnitor_naturality _
    rw [h₂, right_eq_add] at h
    rw [unitors_equal] at h
    rw [← cancel_epi (ρ_ (𝟙_ C.carrier)).hom, ← rightUnitor_naturality]
    rw [h, Limits.comp_zero]
  refine ⟨η' (𝟙_ C.carrier), fun c => ?_⟩
  -- the value at `c ⊠ 1`
  have hR : η' c = d c + unitRightMul (η' (𝟙_ C.carrier)) c := by
    have h := hnη' ((ρ_ (c ⊗ 𝟙_ C.carrier)).hom ≫ (ρ_ c).hom)
    rw [key, Preadditive.add_comp] at h
    rw [← cancel_epi ((ρ_ (c ⊗ 𝟙_ C.carrier)).hom ≫ (ρ_ c).hom), h, Preadditive.comp_add]
    simp [unitRightMul]
  -- the value at `1 ⊠ c`
  have hL : η' c = unitLeftMul (η' (𝟙_ C.carrier)) c := by
    have h := hnη' (((λ_ (𝟙_ C.carrier)).hom ▷ c) ≫ (λ_ c).hom)
    rw [key, hd1] at h
    rw [← cancel_epi (((λ_ (𝟙_ C.carrier)).hom ▷ c) ≫ (λ_ c).hom), h]
    simp only [MonoidalPreadditive.zero_whiskerRight, zero_add, unitLeftMul,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, leftUnitor_naturality]
  rw [← hL, hR, add_sub_cancel_right]

end HigherFusion
