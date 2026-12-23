/-
Biadjoint free module endofunctors of the regular module from dual pairs.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Biadjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor
import Canon.Lemmas.Bicategory.DualityFull
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair

/-!
# Tensoring with dual objects

For a dual pair `(L, R)` of a monoidal bicategory, tensoring on the right with `R` and with `L`
are biadjoint module endofunctors of the regular module: the coevaluation and the evaluation
extend from the unit to module transformations, whose zigzags are the conjugated cusps at the unit.

* `HigherFusion.ModuleTwoFunctor.exists_isBiadjunction_freeFunctor`: the biadjunction.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

open MonoidalBicategory TensorAssociator TensorUnit TwoUnitors ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}

variable (x y : C)

/-- The comparison at the unit of two free module 2-functors in succession, followed by the right
unitor. -/
def freeCompUnitIso (c : C) :
    (((regular MC).freeFunctor x).comp ((regular MC).freeFunctor y)).χApp c MC.tensorUnit.unit ≫
        (((regular MC).freeFunctor x).comp ((regular MC).freeFunctor y)).map
          (MC.tensorUnit.rApp c) ≅
      MC.tensorHom (𝟙 c) (MC.tensorHom (MC.tensorUnit.lApp x) (𝟙 y)) ≫ MC.assocInvApp c x y :=
  α_ _ _ _ ≪≫ whiskerLeftIso (MC.assocInvApp c (MC.tensorObj MC.tensorUnit.unit x) y)
    (MC.compRightId (MC.assocInvApp c MC.tensorUnit.unit x)
        (MC.tensorHom (MC.tensorUnit.rApp c) (𝟙 x)) y ≪≫
      MC.tensorHomIso (whiskerLeftIso _ (MC.twoUnitors.middleApp c x).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (MC.assocInvHomId c MC.tensorUnit.unit x) _ ≪≫ λ_ _)
        (Iso.refl (𝟙 y))) ≪≫
    (MC.assocInvNat (𝟙 c) (MC.tensorUnit.lApp x) (𝟙 y)).symm

variable {x y}

/-- The components of a transformation to the identity from two free module 2-functors in
succession. -/
theorem nonempty_counitApp {e : MC.tensorObj x y ⟶ MC.tensorUnit.unit}
    (ε : ((regular MC).freeFunctor x).comp ((regular MC).freeFunctor y) ⟶
      ModuleTwoFunctor.id (regular MC))
    (i : ε.trans.app MC.tensorUnit.unit ≅ MC.tensorHom (MC.tensorUnit.lApp x) (𝟙 y) ≫ e)
    (c : C) :
    Nonempty (ε.trans.app c ≅
      MC.assocApp c x y ≫ MC.tensorHom (𝟙 c) e ≫ MC.tensorUnit.rApp c) := by
  let K := ((regular MC).freeFunctor x).comp ((regular MC).freeFunctor y)
  let I := MC.tensorUnit.unit
  let W := MC.tensorHom (MC.tensorUnit.lApp x) (𝟙 y)
  let p : MC.tensorObj (MC.tensorObj c x) y ⟶ c := ε.trans.app c
  let q : MC.tensorObj (MC.tensorObj (MC.tensorObj c I) x) y ⟶ MC.tensorObj c I :=
    ε.trans.app (MC.tensorObj c I)
  let κ : K.χApp c I ≫ q ≅ MC.tensorHom (𝟙 c) (ε.trans.app I) ≫ 𝟙 _ := ε.comparison c I
  let ν : K.map (MC.tensorUnit.rApp c) ≫ p ≅ q ≫ MC.tensorUnit.rApp c :=
    ε.trans.naturality (MC.tensorUnit.rApp c)
  have key : (MC.tensorHom (𝟙 c) W ≫ MC.assocInvApp c x y) ≫ p ≅
      (MC.tensorHom (𝟙 c) W ≫ MC.tensorHom (𝟙 c) e) ≫ MC.tensorUnit.rApp c :=
    whiskerRightIso (freeCompUnitIso x y c).symm p ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ν ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (κ ≪≫ ρ_ _ ≪≫
        MC.tensorHomIso (Iso.refl _) i ≪≫ (MC.compLeftId c W e).symm) _
  obtain ⟨j, -⟩ := SymBicatGeneral.exists_whiskerLeftIso_eq
    (MC.isEquivalence_tensorHom (isEquivalence_id c)
      (MC.isEquivalence_tensorHom (isEquivalence_app MC.tensorUnit.leftUnitor x).1 (isEquivalence_id y)))
    ((α_ _ _ _).symm ≪≫ key ≪≫ α_ _ _ _)
  exact ⟨(λ_ p).symm ≪≫ whiskerRightIso (MC.assocHomInvId c x y).symm p ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ j⟩

/-- The components of a transformation from the identity to two free module 2-functors in
succession. -/
theorem nonempty_unitApp {d : MC.tensorUnit.unit ⟶ MC.tensorObj x y}
    (η : ModuleTwoFunctor.id (regular MC) ⟶
      ((regular MC).freeFunctor x).comp ((regular MC).freeFunctor y))
    (i : η.trans.app MC.tensorUnit.unit ≅ d ≫ MC.tensorHom (MC.lInv x) (𝟙 y))
    (c : C) :
    Nonempty (η.trans.app c ≅
      MC.rInv c ≫ MC.tensorHom (𝟙 c) d ≫ MC.assocInvApp c x y) := by
  let K := ((regular MC).freeFunctor x).comp ((regular MC).freeFunctor y)
  let I := MC.tensorUnit.unit
  let W := MC.tensorHom (MC.tensorUnit.lApp x) (𝟙 y)
  let p : c ⟶ MC.tensorObj (MC.tensorObj c x) y := η.trans.app c
  let q : MC.tensorObj c I ⟶ MC.tensorObj (MC.tensorObj (MC.tensorObj c I) x) y :=
    η.trans.app (MC.tensorObj c I)
  let d' : I ⟶ MC.tensorObj (MC.tensorObj I x) y := η.trans.app I
  let κ : 𝟙 _ ≫ q ≅ MC.tensorHom (𝟙 c) d' ≫ K.χApp c I := η.comparison c I
  let ν : MC.tensorUnit.rApp c ≫ p ≅ q ≫ K.map (MC.tensorUnit.rApp c) :=
    η.trans.naturality (MC.tensorUnit.rApp c)
  have m : d' ≫ W ≅ d :=
    whiskerRightIso i W ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso d (MC.compRightId (MC.lInv x)
      (MC.tensorUnit.lApp x) y ≪≫ MC.tensorHomIso (MC.lInvHomId x) (Iso.refl _) ≪≫
      MC.tensorIdIso x y) ≪≫ ρ_ d
  exact ⟨(λ_ p).symm ≪≫ whiskerRightIso (MC.rInvHomId c).symm p ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (ν ≪≫ whiskerRightIso ((λ_ q).symm ≪≫ κ) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (freeCompUnitIso x y c) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (MC.compLeftId c d' W ≪≫ MC.tensorHomIso (Iso.refl _) m) _)⟩

/-- **Tensoring on the right with dual objects gives biadjoint module endofunctors of the regular
module.** -/
theorem exists_isBiadjunction_freeFunctor (P : MC.DualPair) :
    ∃ (η : ModuleTwoFunctor.id (regular MC) ⟶
        ((regular MC).freeFunctor P.right).comp ((regular MC).freeFunctor P.left))
      (ε : ((regular MC).freeFunctor P.left).comp ((regular MC).freeFunctor P.right) ⟶
        ModuleTwoFunctor.id (regular MC)),
      IsBiadjunction η ε := by
  let I := MC.tensorUnit.unit
  let Fg := (regular MC).freeFunctor P.right
  let Gh := (regular MC).freeFunctor P.left
  let L := P.left
  let R := P.right
  obtain ⟨η, ⟨iη⟩⟩ := exists_app_unit_iso (F := ModuleTwoFunctor.id (regular MC)) (G := Fg.comp Gh)
    (P.coev ≫ MC.tensorHom (MC.lInv R) (𝟙 L))
  obtain ⟨ε, ⟨iε⟩⟩ := exists_app_unit_iso (F := Gh.comp Fg) (G := ModuleTwoFunctor.id (regular MC))
    (MC.tensorHom (MC.tensorUnit.lApp L) (𝟙 R) ≫ P.ev)
  obtain ⟨jε⟩ := nonempty_counitApp ε iε R
  obtain ⟨jη⟩ := nonempty_unitApp η iη L
  let ηI : I ⟶ MC.tensorObj (MC.tensorObj I R) L := η.trans.app I
  let εI : MC.tensorObj (MC.tensorObj I L) R ⟶ I := ε.trans.app I
  let εR : MC.tensorObj (MC.tensorObj R L) R ⟶ R := ε.trans.app R
  let εIR : MC.tensorObj (MC.tensorObj (MC.tensorObj I R) L) R ⟶ MC.tensorObj I R :=
    ε.trans.app (MC.tensorObj I R)
  let ηL : L ⟶ MC.tensorObj (MC.tensorObj L R) L := η.trans.app L
  let ηIL : MC.tensorObj I L ⟶ MC.tensorObj (MC.tensorObj (MC.tensorObj I L) R) L :=
    η.trans.app (MC.tensorObj I L)
  let nε : MC.tensorHom (MC.tensorHom (MC.lInv R) (𝟙 L)) (𝟙 R) ≫ εIR ≅ εR ≫ MC.lInv R :=
    ε.trans.naturality (MC.lInv R)
  let nη : MC.tensorUnit.lApp L ≫ ηL ≅
      ηIL ≫ MC.tensorHom (MC.tensorHom (MC.tensorUnit.lApp L) (𝟙 R)) (𝟙 L) :=
    η.trans.naturality (MC.tensorUnit.lApp L)
  -- the zigzags at the unit are the conjugated cusps
  let zigI : MC.tensorHom ηI (𝟙 R) ≫ εIR ≅ 𝟙 (MC.tensorObj I R) :=
    whiskerRightIso (MC.tensorHomIso iη (Iso.refl _) ≪≫ (MC.compRightId P.coev _ R).symm) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (nε ≪≫ whiskerRightIso jε _) ≪≫
      (λ_ _).symm ≪≫ whiskerRightIso (modIso MC.tensorUnit.leftUnitor.unit R) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (MC.tensorUnit.lApp R)
        (show MC.lInv R ≫ MC.tensorHom P.coev (𝟙 R) ≫
            (MC.assocApp R L R ≫ MC.tensorHom (𝟙 R) P.ev ≫ MC.tensorUnit.rApp R) ≫ MC.lInv R ≅
          MC.lInv R from whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso P.cuspRight (MC.lInv R) ≪≫ λ_ _) ≪≫
      (modIso MC.tensorUnit.leftUnitor.unit R).symm
  let zagI : ηIL ≫ MC.tensorHom εI (𝟙 L) ≅ 𝟙 (MC.tensorObj I L) :=
    whiskerLeftIso _ (MC.tensorHomIso iε (Iso.refl _) ≪≫
      (MC.compRightId (MC.tensorHom (MC.tensorUnit.lApp L) (𝟙 R)) P.ev L).symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (nη.symm ≪≫ whiskerLeftIso _ jη) _ ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso _ (show 𝟙 _ ≅ MC.tensorUnit.lApp L ≫ MC.lInv L from
        modIso MC.tensorUnit.leftUnitor.unit L) ≪≫
      (show ((MC.tensorUnit.lApp L ≫ MC.rInv L ≫ MC.tensorHom (𝟙 L) P.coev ≫
            MC.assocInvApp L R L) ≫ MC.tensorHom P.ev (𝟙 L)) ≫
            MC.tensorUnit.lApp L ≫ MC.lInv L ≅
          MC.tensorUnit.lApp L ≫ (MC.rInv L ≫ MC.tensorHom (𝟙 L) P.coev ≫
            MC.assocInvApp L R L ≫ MC.tensorHom P.ev (𝟙 L) ≫ MC.tensorUnit.lApp L) ≫ MC.lInv L
          from Iso.refl _ ≪⊗≫ Iso.refl _) ≪≫
      whiskerLeftIso (MC.tensorUnit.lApp L)
        (whiskerRightIso P.cuspLeft (MC.lInv L) ≪≫ λ_ _) ≪≫
      (modIso MC.tensorUnit.leftUnitor.unit L).symm
  refine ⟨η, ε, fun c => ?_, fun c => ?_⟩
  · exact IsEquivalence.of_iso (zigTransformationApp η ε c) (isEquivalence_app_of_unit _
      (IsEquivalence.of_iso (zigI.symm ≪≫ (zigTransformationApp η ε I).symm)
        (isEquivalence_id _)) c)
  · exact IsEquivalence.of_iso (zagTransformationApp η ε c) (isEquivalence_app_of_unit _
      (IsEquivalence.of_iso (zagI.symm ≪≫ (zagTransformationApp η ε I).symm)
        (isEquivalence_id _)) c)

end HigherFusion.ModuleTwoFunctor
