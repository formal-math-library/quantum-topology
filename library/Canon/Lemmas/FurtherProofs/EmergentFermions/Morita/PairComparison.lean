/-
Joining the actions of two objects commutes with the endofunctors.
-/
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassFunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseCell

/-!
# Joining two actions passes the endofunctors

Let `M` be a module 2-category over `C`. Acting with `b` and then with `a` on `M` is acting with
`a ⊗ b`. All three actions are module 2-functors over the endofunctors of `M`, and the comparison
commutes with the endofunctors, naturally.

* `FurtherProofs.EmergentFermions.pairPassComparison`: the comparison.
* `FurtherProofs.EmergentFermions.pairPassComparison_natural`: it is natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}

/-- The associativity cells of a module 2-functor are natural at identities. -/
theorem squareComm_assocId {N : Type u₃} [Bicategory.{w₃, v₃} N] {B : ModuleTwoCategory MC N}
    (F : ModuleTwoFunctor A B) (a b : C) {m m' : M} (x : m ⟶ m') :
    SquareComm
      (pasteNat (F.χNat (𝟙 (MC.tensorObj a b)) x)
        (F.toPseudofunctor.mapSquare (A.assocIdNat a b x)))
      (pasteNat (B.assocIdNat a b (F.map x))
        (pasteNat (B.actNat (idNat (𝟙 a)) (F.χNat (𝟙 b) x)) (F.χNat (𝟙 a) (A.actHom (𝟙 b) x))))
      (F.ω a b m).hom (F.ω a b m').hom :=
  SymBicatComp.aux2_congr (ModuleTwoFunctor.χNat_tensorId_leg F a b x) (pasteNat_changeLeg _ _ _)
    (isoNat_changeLeg (B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (F.map x)))
      (F.ω_naturality (𝟙 a) (𝟙 b) x :
        SymBicatComp.aux2_IsoNat _ _ (F.ω a b m).hom (F.ω a b m').hom))

/-- The associativity cells of module 2-functors are natural along a 1-morphism followed by a
module transformation. -/
theorem squareComm_assocTrans {N : Type u₃} [Bicategory.{w₃, v₃} N] {B : ModuleTwoCategory MC N}
    {F F' : ModuleTwoFunctor A B} (θ : F ⟶ F') (a b : C) {m m' : M} (x : m ⟶ m') :
    SquareComm
      (pasteNat (sqVPaste (B.assocIdNat a b (F.map x)) (B.assocIdNat a b (θ.trans.app m')))
        (pasteNat (sqVPaste (B.actNat (idNat (𝟙 a)) (F.χNat (𝟙 b) x))
            (B.actNat (idNat (𝟙 a)) (θ.comparison b m').symm))
          (sqVPaste (F.χNat (𝟙 a) (A.actHom (𝟙 b) x)) (θ.comparison a (A.actObj b m')).symm)))
      (pasteNat (sqVPaste (F.χNat (𝟙 (MC.tensorObj a b)) x)
          (θ.comparison (MC.tensorObj a b) m').symm)
        (sqVPaste (F.toPseudofunctor.mapSquare (A.assocIdNat a b x))
          (θ.trans.naturality (A.assocApp a b m')).symm))
      (F.ω a b m).inv (F'.ω a b m').inv := by
  have h := (SquareComm.inv _ _ (squareComm_assocId F a b x)).sqVPaste
    (SquareComm.inv _ _ (squareComm_assocCell θ a b m'))
  unfold cmpSq₂ at h
  rw [show (Iso.refl (𝟙 a ≫ 𝟙 a)).symm = idNat (𝟙 a) from (idNat_id_eq_refl a).symm,
    ← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at h
  exact h

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

section Exchange

variable {F F' : LinearModuleEnd k A} (θ : F ⟶ F') {m m' : M} (x : m ⟶ m')

/-- The exchange at an identity is pasted from the two actions on 1-morphisms. -/
theorem legsComm_passActNat_mergeRight (c : C) :
    LegsComm (sqVPaste (F.1.χNat (𝟙 c) x) (θ.hom.comparison c m').symm) (passActNat θ (𝟙 c) x)
      (A.mergeRight c (F.1.map x) (θ.hom.trans.app m')).hom (𝟙 _) :=
  (LegsComm.inv (actSplit A (𝟙 c) _ _) (Iso.refl _) (legsComm_passActNat θ (𝟙 c) x)).of_eq
    (congrArg Iso.inv (Iso.ext (actSplit_identity A c _ _) :
      actSplit A (𝟙 c) _ _ = (A.mergeRight c _ _).symm)) rfl

/-- The exchange at an identity, acted on by an object. -/
theorem legsComm_actBy_passActNat (a b : C) :
    LegsComm (sqVPaste (A.actNat (idNat (𝟙 a)) (F.1.χNat (𝟙 b) x))
        (A.actNat (idNat (𝟙 a)) (θ.hom.comparison b m').symm))
      ((A.actBy a).mapSquare (passActNat θ (𝟙 b) x))
      (A.mergeRight₂ a b (F.1.map x) (θ.hom.trans.app m')).hom
      (A.mergeRight a (F.1.map (A.actHom (𝟙 b) x)) (θ.hom.trans.app (A.actObj b m'))).hom := by
  have h := ((A.actBy a).mapSquare_sqVPaste (F.1.χNat (𝟙 b) x) (θ.hom.comparison b m').symm).comp
    ((A.actBy a).mapSquare_legsComm (legsComm_passActNat_mergeRight θ x b))
  rw [A.actBy_mapSquare, A.actBy_mapSquare] at h
  have e {p q r : M} (y : p ⟶ q) (z : q ⟶ r) :
      ((A.actBy a).mapComp y z).inv = (A.mergeRight a y z).hom :=
    congrArg Iso.hom (A.actBy_mapComp a y z)
  exact h.of_eq (congrArg (· ≫ _) (e _ _))
    ((congrArg₂ (· ≫ ·) (e _ _) ((A.actBy a).map₂_id _)).trans (Category.comp_id _))

/-- The associativity cells of endofunctors commute with the exchange. -/
theorem squareComm_passActNat (a b : C) :
    SquareComm
      (pasteNat (A.assocIdNat a b ((evalModule k A).actHom θ x))
        (pasteNat ((A.actBy a).mapSquare (passActNat θ (𝟙 b) x))
          (passActNat θ (𝟙 a) (A.actHom (𝟙 b) x))))
      (pasteNat (passActNat θ (𝟙 (MC.tensorObj a b)) x)
        ((evalModule k A).actNat (idNat θ) (A.assocIdNat a b x)))
      ((F.1.ω a b m).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm).hom
      ((F'.1.ω a b m').symm ≪≫ whiskerLeftIso _ (ρ_ _).symm).hom :=
  (SquareComm.of_legsComm_iso (A.mergeRight (MC.tensorObj a b) (F.1.map x)
    (θ.hom.trans.app m')) (Iso.refl _)
    (LegsComm.pasteNat (A.assocIdNat_comp a b (F.1.map x) (θ.hom.trans.app m'))
      (LegsComm.pasteNat (legsComm_actBy_passActNat θ x a b)
        (legsComm_passActNat_mergeRight θ (A.actHom (𝟙 b) x) a)))
    (LegsComm.pasteNat (legsComm_passActNat_mergeRight θ x (MC.tensorObj a b)) (LegsComm.refl _))
    (squareComm_assocTrans θ.hom a b x)).comp
      ((SquareComm.inv _ _ (squareComm_actNat k A θ (A.assocIdNat a b x))).whiskerLeft
        (passActNat θ (𝟙 _) x))

end Exchange

section Pairing

variable (F : LinearModuleEnd k A) (a b : C) (m : M)

/-- The exchange with a tensor product, followed by the associativity, is an equivalence. -/
theorem isEquivalence_pairSource : Bicategory.IsEquivalence
    (F.1.χApp (MC.tensorObj a b) m ≫ (evalModule k A).actHom (𝟙 F) (A.assocApp a b m)) :=
  IsEquivalence.comp (F.1.isEquivalence_χApp _ m)
    (Bicategory.isEquivalence_map ((evalModule k A).actBy F) (A.isEquivalence_assocApp a b m))

/-- Joining two actions commutes with the exchange. -/
def pairPassComparison :
    ((actPassFunctor k A b).comp (actPassFunctor k A a)).χApp F m ≫
        (pairTrans A a b).app ((evalModule k A).actObj F m) ≅
      (evalModule k A).actHom (𝟙 F) ((pairTrans A a b).app m) ≫
        (actPassFunctor k A (MC.tensorObj a b)).χApp F m :=
  inverseCell (isEquivalence_pairSource F a b m)
    (pasteUnit (backUnit F (MC.tensorObj a b) m)
      (((evalModule k A).actBy F).mapUnitIso (A.assocUnit a b m)))
    (pasteUnit (A.assocUnit a b (F.1.obj m))
      (pasteUnit ((A.actBy a).mapUnitIso (backUnit F b m)) (backUnit F a (A.actObj b m))))
    ((F.1.ω a b m).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm)

end Pairing

/-- **Joining two actions commutes naturally with the endofunctors.** -/
theorem pairPassComparison_natural (a b : C) : ComparisonNatural
    (F := (actPassFunctor k A b).comp (actPassFunctor k A a))
    (G := actPassFunctor k A (MC.tensorObj a b)) (t := pairTrans A a b)
    (fun F m => pairPassComparison F a b m) := fun θ x =>
  inverseCell_squareComm (isEquivalence_pairSource _ a b _) (isEquivalence_pairSource _ a b _)
    (IsInverseSquare.pasteUnit_squareComm (isInverseSquare_backNat θ (𝟙 (MC.tensorObj a b)) x)
      ((evalModule k A).actNat_unit_squareComm θ _ _ (isInverseSquare_assocInvIdNat A a b x)))
    (IsInverseSquare.pasteUnit_squareComm
      (isInverseSquare_assocInvIdNat A a b ((evalModule k A).actHom θ x))
      (IsInverseSquare.pasteUnit_squareComm ((isInverseSquare_backNat θ (𝟙 b) x).map (A.actBy a))
        (isInverseSquare_backNat θ (𝟙 a) (A.actHom (𝟙 b) x))))
    (squareComm_passActNat θ x a b)

end FurtherProofs.EmergentFermions

end
