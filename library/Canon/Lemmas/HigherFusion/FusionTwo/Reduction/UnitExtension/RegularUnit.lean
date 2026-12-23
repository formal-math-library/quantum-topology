/-
The free module 2-functor at the unit of the regular module is the identity.
-/
import Canon.HigherFusion.FusionTwo.ModuleUnitor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModuleTwoFunctorEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Descent
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation

/-!
# The free module 2-functor at the unit

Seen through `- ⊗ I`, the right unitor after the transformation `χ_{c,I}` is the map of free
module 2-functors at the left unitor of `I`; the 2-cells are the middle 2-unitors.

* `HigherFusion.ModuleTwoFunctor.evalRightUnitorIso`: the invertible modification.
* `HigherFusion.ModuleTwoFunctor.exists_freeFunctor_unit_to_id`: the right unitors are an
  equivalence of module 2-functors from the free one at the unit to the identity.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

open ActionData ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (MC : MonoidalBicategory C)

/-- The left unitor at an identity of the unit, with an identity as leg. -/
theorem lNat_id (a : C) :
    whiskerRightIso (MC.tensorIdIso MC.tensorUnit.unit a).symm (MC.tensorUnit.lApp a) ≪≫
      MC.tensorUnit.lNat (𝟙 a) = (idNat (MC.tensorUnit.lApp a)).symm := by
  have h := MC.tensorUnit.leftUnitor.hom.naturality_id a
  have h' : (MC.tensorUnit.lNat (𝟙 a)).hom =
      (MC.tensorIdIso MC.tensorUnit.unit a).hom ▷ MC.tensorUnit.lApp a ≫
        (λ_ (MC.tensorUnit.lApp a)).hom ≫ (ρ_ (MC.tensorUnit.lApp a)).inv := by
    refine Eq.trans ?_ (h.trans ?_)
    · exact (Category.comp_id _).symm.trans
        (congrArg (fun z => _ ≫ z) (Bicategory.whiskerLeft_id _ _).symm)
    · refine congrArg (fun z => z ▷ _ ≫ _) ?_
      change MC.tensor.map₂ (𝟙 _) ≫ _ = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
  ext
  simp [idNat, h']

/-- **The middle 2-unitor as a modification.** -/
def evalRightUnitorIso :
    (((regular MC).freeFunctor MC.tensorUnit.unit).evalTrans MC.tensorUnit.unit) ≫
        Pseudofunctor.StrongTrans.postWhisker MC.tensorUnit.rightUnitor.hom
          ((regular MC).freeFunctor MC.tensorUnit.unit).toPseudofunctor ≅
      (regular MC).freeMapTrans (MC.tensorUnit.lApp MC.tensorUnit.unit) ≫
        leftUnitTransInv ((regular MC).freeFunctor MC.tensorUnit.unit).toPseudofunctor :=
  Pseudofunctor.StrongTrans.isoMk
    (fun c => (whiskerLeftIso _ (MC.twoUnitors.mu c MC.tensorUnit.unit) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (Reduction.modAppIso (regular MC).assoc.counit
        ((c, MC.tensorUnit.unit), MC.tensorUnit.unit)) _ ≪≫ λ_ _) ≪≫
      (ρ_ _).symm)
    fun {c d} f => by
      let I := MC.tensorUnit.unit
      let B := regular MC
      let J := B.freeFunctor I
      let L := J.evalLeg I f
      let p := B.assoc.inv.naturality ((f ×ₘ 𝟙 I) ×ₘ 𝟙 I)
      let q := B.assocNat f (𝟙 I) (𝟙 I)
      let r := B.actNat (idNat f) (B.unitNat (𝟙 I))
      have hμ : SquareComm (B.actNat (MC.tensorUnit.rNat f) (idNat (𝟙 I))) (pasteNat q r)
          (MC.twoUnitors.mu c I).hom (MC.twoUnitors.mu d I).hom := B.mu_naturality f (𝟙 I)
      have hc : SquareComm (pasteNat p q) (idNat _)
          (Reduction.modAppIso B.assoc.counit ((c, I), I)).hom
          (Reduction.modAppIso B.assoc.counit ((d, I), I)).hom := by
        have h : SquareComm _ _ (Reduction.modAppIso B.assoc.counit ((c, I), I)).hom
            (Reduction.modAppIso B.assoc.counit ((d, I), I)).hom :=
          B.assoc.counit.hom.as.naturality ((f ×ₘ 𝟙 I) ×ₘ 𝟙 I)
        rw [naturality_id_eq_idNat', naturality_comp_eq_pasteNat] at h
        exact h
      have h := (SquareComm.whiskerLeft p hμ).comp <| (SquareComm.associator_inv p q r).comp <|
        (hc.whiskerRight r).comp (SquareComm.leftUnitor_hom r)
      have hl : whiskerRightIso L _ ≪≫ r =
          B.actNat (idNat f) (idNat (MC.tensorUnit.lApp I)).symm := by
        refine (congrArg (fun t => whiskerRightIso t _ ≪≫ r) ?_).trans
          ((B.toActionData.actNat_firstLegRight (MC.tensorIdIso I I).symm (idNat f)
            (B.unitNat (𝟙 I))).trans (congrArg (B.actNat (idNat f)) (lNat_id MC I)))
        refine congrArg (fun t => B.actHomIso (Iso.refl f) t) (Iso.ext ?_)
        exact congrArg Iso.inv (Iso.ext (B.freePseudofunctor_mapId I I) :
          (B.freePseudofunctor I).mapId I = B.actIdIso I I)
      have h₁ := isoNat_changeLeg L h
      have h₂ : SquareComm (pasteNat (J.evalNat I f)
          (J.toPseudofunctor.mapSquare (MC.tensorUnit.rNat f))) _ _ _ :=
        aux2_congr ((pasteNat_changeLeg L p _).trans (congrArg
          (fun t => (pasteNat (J.evalNat I f) t).hom) (B.free_mapSquare I _).symm))
          (congrArg Iso.hom hl) h₁
      have h₃ := h₂.comp (SquareComm.inv (ρ_ _) (ρ_ _) (SquareComm.rightUnitor_hom _))
      have h₄ := aux2_congr
        (congrArg Iso.hom (naturality_comp_eq_pasteNat (J.evalTrans I)
          (Pseudofunctor.StrongTrans.postWhisker MC.tensorUnit.rightUnitor.hom
            J.toPseudofunctor) f)).symm
        (congrArg Iso.hom (naturality_comp_eq_pasteNat (B.freeMapTrans (MC.tensorUnit.lApp I))
          (leftUnitTransInv J.toPseudofunctor) f)).symm h₃
      exact h₄

/-- **The free module 2-functor at the unit is the identity**, with the right unitors as
components. -/
theorem exists_freeFunctor_unit_to_id :
    ∃ θ : (regular MC).freeFunctor MC.tensorUnit.unit ⟶ ModuleTwoFunctor.id (regular MC),
      (∀ c, θ.trans.app c = MC.tensorUnit.rApp c) ∧ Bicategory.IsEquivalence θ := by
  let I := MC.tensorUnit.unit
  let J := (regular MC).freeFunctor I
  let t : J.toPseudofunctor ⟶ (ModuleTwoFunctor.id (regular MC)).toPseudofunctor :=
    MC.tensorUnit.rightUnitor.hom
  have hr : ∀ c, Bicategory.IsEquivalence (t.app c) := fun c =>
    Bicategory.isEquivalence_app MC.tensorUnit.rightUnitor c
  have hJ : ∀ c d, (J.toPseudofunctor.mapFunctor c d).IsEquivalence := fun c d =>
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor (θ := t)
      (fun c => by
        obtain ⟨g, ⟨u⟩, ⟨v⟩⟩ := hr c
        exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u v, rfl⟩) c d
  obtain ⟨Einv, -, ⟨ε⟩⟩ := J.isEquivalence_evalHom I
  let Φ := evalRightUnitorIso MC
  obtain ⟨θ, hθ⟩ := exists_transformation_of_postWhisker (F' := ModuleTwoFunctor.id (regular MC))
    J t (Einv ≫ (regular MC).freeMap (MC.tensorUnit.lApp I) ≫ leftUnitTransformationInv J)
    (whiskerLeftIso Einv.trans Φ.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (⟨ε.hom.1, ε.inv.1, congrArg Subtype.val ε.hom_inv_id,
        congrArg Subtype.val ε.inv_hom_id⟩ :
          Einv.trans ≫ J.evalTrans I ≅ 𝟙 _) _ ≪≫ λ_ _)
  refine ⟨θ, fun c => by rw [hθ]; rfl, isEquivalence_of_app θ fun c => by rw [hθ]; exact hr c⟩

end HigherFusion.ModuleTwoFunctor
