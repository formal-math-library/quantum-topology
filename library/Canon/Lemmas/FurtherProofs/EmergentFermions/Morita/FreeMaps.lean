/-
Maps of free module 2-functors at 2-morphisms, identities and composites.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ComparisonSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Module.CompositeModifications
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.FreeMap

/-!
# Functoriality of maps of free module 2-functors

A 1-morphism `g : x ⟶ y` of a module 2-category gives a module transformation `c ▷ g` from
`c ↦ c ▷ x` to `c ↦ c ▷ y`. It is functorial in `g`.

* `HigherFusion.ModuleTwoCategory.freeMap₂`: the modification of a 2-morphism.
* `HigherFusion.ModuleTwoCategory.freeMapId`: the transformation of an identity.
* `HigherFusion.ModuleTwoCategory.freeMapComp`: the transformation of a composite.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory FarTopology.Fusion SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) {x y z : M}

/-- A 2-morphism gives a modification of maps of free module 2-functors. -/
def freeMap₂ {g h : x ⟶ y} (η : g ⟶ h) : A.freeMap g ⟶ A.freeMap h :=
  ⟨⟨⟨fun c => (A.actBy c).map₂ η, fun {c d} f =>
    ModuleTwoFunctor.actNat_natural A.toActionData (aux2_id (idNat f))
      (show 𝟙 x ◁ η ≫ (idNat h).inv = (idNat g).inv ≫ η ▷ 𝟙 y by simp [idNat])⟩⟩,
    isModuleModification_of_legsComm (θ := A.freeMap g) (θ' := A.freeMap h) _ fun c d =>
      (pairTrans A c d).naturality_naturality η⟩

/-- The squares of the map of an identity. -/
theorem freeMapTrans_naturality_id {c d : C} (f : c ⟶ d) :
    (A.freeMapTrans (𝟙 x)).naturality f = A.act.mapSquare (idNat (f ×ₘ 𝟙 x : (c, x) ⟶ (d, x))) :=
  congrArg A.act.mapSquare (Iso.ext (Prod.ext rfl
    (show (idNat (𝟙 x)).inv = (idNat (𝟙 x)).hom by rw [idNat_id_eq_refl]; rfl)))

/-- The squares of the map of a composite. -/
theorem freeMapTrans_naturality_comp (g : x ⟶ y) (h : y ⟶ z) {c d : C} (f : c ⟶ d) :
    (A.freeMapTrans (g ≫ h)).naturality f =
      A.actNat (idNat f) (pasteNat (idNat g).symm (idNat h).symm) :=
  congrArg (A.actNat (idNat f)) (Iso.ext (by simp [idNat, pasteNat]))

/-- The map of an identity is an identity. -/
def freeMapId (x : M) : A.freeMap (𝟙 x) ≅ 𝟙 (A.freeFunctor x) :=
  ModuleTwoFunctor.isoMk (Pseudofunctor.StrongTrans.isoMk (fun c => A.actIdIso c x)
    fun {c d} f => by
      have h := SquareComm.mapId_hom A.act (f ×ₘ 𝟙 x : (c, x) ⟶ (d, x))
      rw [← freeMapTrans_naturality_id] at h
      have e : (𝟙 (A.freePseudofunctor x) : _ ⟶ A.freePseudofunctor x).naturality f =
          idNat ((A.freePseudofunctor x).map f) := naturality_id_eq_idNat' (A.freePseudofunctor x) f
      exact (congrArg (fun t => (A.freePseudofunctor x).map f ◁ (A.actIdIso d x).hom ≫ t)
        (congrArg Iso.hom e)).trans h)
    (isModuleModification_of_legsComm (θ := A.freeMap (𝟙 x)) (θ' := 𝟙 (A.freeFunctor x)) _
      fun c d => by
        have h := (pairTrans A c d).naturality_id x
        have e₁ : ((A.actBy (MC.tensorObj c d)).mapId x).hom =
            (A.actIdIso (MC.tensorObj c d) x).hom := actBy_mapId A _ x
        have e₂ : (((A.actBy d).comp (A.actBy c)).mapId x).hom = (A.mergeId₂ c d x).hom := by
          change (A.actBy c).map₂ ((A.actBy d).mapId x).hom ≫ ((A.actBy c).mapId _).hom = _
          rw [actBy_mapId, actBy_mapId]
          rfl
        rw [e₁, e₂] at h
        refine Eq.trans ?_ h.symm
        let χ := actInvApp A c d x
        let i := (A.actHomIso (Iso.refl (𝟙 c)) (A.actIdIso d x)).hom
        let j := (A.actIdIso c (A.actObj d x)).hom
        change i ▷ χ ≫ (j ▷ χ ≫ (λ_ χ).hom) ≫ (ρ_ χ).inv =
          (i ≫ j) ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv
        simp only [comp_whiskerRight, Category.assoc])

/-- The map of a composite is the composite of the maps. -/
def freeMapComp (g : x ⟶ y) (h : y ⟶ z) : A.freeMap (g ≫ h) ≅ A.freeMap g ≫ A.freeMap h :=
  ModuleTwoFunctor.isoMk (Pseudofunctor.StrongTrans.isoMk (fun c => (A.mergeRight c g h).symm)
    fun {c d} f => by
      have hm := SquareComm.inv _ _ (A.mergeRight_squareComm f (idNat g).symm (idNat h).symm)
      rw [← A.freeMapTrans_naturality_comp] at hm
      have e := naturality_comp_eq_pasteNat (A.freeMapTrans g) (A.freeMapTrans h) f
      exact (congrArg (fun t => (A.freePseudofunctor x).map f ◁ (A.mergeRight d g h).inv ≫ t)
        (congrArg Iso.hom e)).trans hm)
    (isModuleModification_of_legsComm (θ := A.freeMap (g ≫ h)) (θ' := A.freeMap g ≫ A.freeMap h) _
      fun c d => by
        have h₂ := LegsComm.inv (((A.actBy d).comp (A.actBy c)).mapComp g h).symm
          ((A.actBy (MC.tensorObj c d)).mapComp g h).symm
          ((pairTrans A c d).naturality_sqVPaste g h)
        have h₃ := LegsComm.inv (A.mergeRight c _ _).symm (Iso.refl _)
          (legsComm_compSquare (A.freeMap g) (A.freeMap h) c d)
        refine LegsComm.of_eq (h₂.comp h₃) ?_ ?_
        · have ed : ((A.actBy d).mapComp g h).hom = (A.mergeRight d g h).inv :=
            congrArg Iso.inv (A.actBy_mapComp d g h)
          have ec : ((A.actBy c).mapComp ((A.actBy d).map g) ((A.actBy d).map h)).inv =
              (A.mergeRight c ((A.actBy d).map g) ((A.actBy d).map h)).hom :=
            congrArg Iso.hom (A.actBy_mapComp c _ _)
          change ((A.actBy c).map₂ ((A.actBy d).mapComp g h).hom ≫ ((A.actBy c).mapComp _ _).hom) ≫
            (A.mergeRight c ((A.actBy d).map g) ((A.actBy d).map h)).hom =
              (A.actBy c).map₂ (A.mergeRight d g h).inv
          rw [← ec, ed]
          exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans
            (Category.comp_id _))
        · exact (Category.comp_id _).trans
            (congrArg Iso.inv (A.actBy_mapComp (MC.tensorObj c d) g h)))

end HigherFusion.ModuleTwoCategory

end
