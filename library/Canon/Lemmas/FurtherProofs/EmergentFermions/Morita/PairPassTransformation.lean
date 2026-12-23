/-
Joining two actions is a transformation.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPassNatural

/-!
# Joining two actions as a transformation

Let `M` be a module 2-category over `C`. Acting with two objects of `C` in succession and acting
with their tensor product are pseudofunctors of the two objects, with values in the endofunctors of
`M` as a module 2-category over its endofunctors. Joining the actions is an equivalence between
these pseudofunctors.

* `FurtherProofs.EmergentFermions.pairPassTrans`: the transformation.
* `FurtherProofs.EmergentFermions.pairPassEquivalence`: it is an adjoint equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- The component of the unit constraint of the action. -/
theorem curryPseudo_act_mapId_app (A : ModuleTwoCategory MC M) (c : C) (m : M) :
    ((curryPseudo A.act).mapId c).hom.as.app m = (A.actIdIso c m).hom := by
  change A.act.map₂ (𝟙 _) ≫ _ = _
  erw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  (A : ModuleTwoCategory MC M) [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [A.IsLinear k]

/-- The unit constraint of two successive actions, read at an object. -/
theorem cellApp_pairSource_mapId (a b : C) (m : M) :
    cellApp k (evalModule k A)
        (((((comm k A).prod (comm k A)).comp
          (OppEnd.monoidal k (evalModule k A)).tensor).mapId (a, b)).hom) m =
      ((A.actBy a).map₂ (A.actIdIso b m).hom ▷ A.actHom (𝟙 a) (𝟙 (A.actObj b m)) ≫
          A.actHom (𝟙 a) (𝟙 (A.actObj b m)) ◁ (A.actIdIso a (A.actObj b m)).hom) ≫
        (ρ_ _).hom ≫ (A.actIdIso a (A.actObj b m)).hom := by
  rw [← curryPseudo_act_mapId_app A b m, ← curryPseudo_act_mapId_app A a (A.actObj b m)]
  refine congrArg₂ (· ≫ ·) rfl ?_
  refine (hcompId_hom_app (A.actBy b) (A.actBy a) m).trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact (actBy_mapId _ _ _).trans (curryPseudo_act_mapId_app A a _).symm

/-- The unit constraint of the action of a tensor product, read at an object. -/
theorem cellApp_pairTarget_mapId (a b : C) (m : M) :
    cellApp k (evalModule k A) (((MC.tensor.comp (comm k A)).mapId (a, b)).hom) m =
      (A.actHomIso (MC.tensorIdIso a b) (Iso.refl (𝟙 m))).hom ≫
        (A.actIdIso (MC.tensorObj a b) m).hom :=
  congrArg (_ ≫ ·) (curryPseudo_act_mapId_app A (MC.tensorObj a b) m)

/-- The composition constraint of two successive actions, read at an object. -/
theorem cellApp_pairSource_mapComp {p q r : C × C} (f : p ⟶ q) (g : q ⟶ r) (m : M) :
    cellApp k (evalModule k A)
        (((((comm k A).prod (comm k A)).comp
          (OppEnd.monoidal k (evalModule k A)).tensor).mapComp f g).hom) m =
      ((A.actBy p.1).map₂ (Twist.actTransComp A f.2 g.2 m).hom ▷ _ ≫
          A.actHom (𝟙 p.1) (A.actHom f.2 (𝟙 m) ≫ A.actHom g.2 (𝟙 m)) ◁
            (Twist.actTransComp A f.1 g.1 (A.actObj r.2 m)).hom) ≫
        ((A.actBy p.1).mapComp (A.actHom f.2 (𝟙 m)) (A.actHom g.2 (𝟙 m))).hom ▷ _ ≫
          (α_ _ _ _).hom ≫ A.actHom (𝟙 p.1) (A.actHom f.2 (𝟙 m)) ◁ ((α_ _ _ _).inv ≫
            ((actTrans A f.1).naturality (A.actHom g.2 (𝟙 m))).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv := by
  refine congrArg₂ (· ≫ ·) rfl ?_
  exact hcompComp_hom_app (actTrans A f.2) (actTrans A g.2) (actTrans A f.1) (actTrans A g.1) m

/-- The composition constraint of the action of a tensor product, read at an object. -/
theorem cellApp_pairTarget_mapComp {p q r : C × C} (f : p ⟶ q) (g : q ⟶ r) (m : M) :
    cellApp k (evalModule k A) (((MC.tensor.comp (comm k A)).mapComp f g).hom) m =
      A.act.map₂ (f := MC.tensorHom (f.1 ≫ g.1) (f.2 ≫ g.2) ×ₘ 𝟙 m)
          (g := (MC.tensorHom f.1 f.2 ≫ MC.tensorHom g.1 g.2) ×ₘ 𝟙 m)
          ((MC.tensor.mapComp f g).hom ×ₘ 𝟙 (𝟙 m)) ≫
        (Twist.actTransComp A (MC.tensorHom f.1 f.2) (MC.tensorHom g.1 g.2) m).hom :=
  rfl

/-- **Joining two actions is a transformation in the two objects.** -/
def pairPassTrans : ((comm k A).prod (comm k A)).comp (OppEnd.monoidal k (evalModule k A)).tensor ⟶
    MC.tensor.comp (comm k A) where
  app X := pairPass k A X.1 X.2
  naturality f := pairPassNat k A f.1 f.2
  naturality_naturality η := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => ?_))
    exact legsComm_joinNat_map₂ A m η.1 η.2
  naturality_id X := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => ?_))
    exact ((legsComm_joinNat_id A m X.1 X.2).of_eq (cellApp_pairSource_mapId k A X.1 X.2 m).symm
      (cellApp_pairTarget_mapId k A X.1 X.2 m).symm).symm
  naturality_comp f g := by
    refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => ?_))
    exact ((legsComm_joinNat_comp A m f.1 g.1 f.2 g.2).of_eq
      (cellApp_pairSource_mapComp k A f g m).symm (cellApp_pairTarget_mapComp k A f g m).symm).symm

/-- Joining two actions is an equivalence. -/
theorem isEquivalence_pairPassTrans : Bicategory.IsEquivalence (pairPassTrans k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X =>
    LinearModuleEnd.isEquivalence_of_app (pairPass k A X.1 X.2) fun m =>
      ⟨A.assocApp X.1 X.2 m, ⟨(actCounit A X.1 X.2 m).symm⟩, ⟨(A.assocUnit X.1 X.2 m).symm⟩⟩

/-- Joining two actions, as an adjoint equivalence. -/
def pairPassEquivalence : Bicategory.Equivalence
    (((comm k A).prod (comm k A)).comp (OppEnd.monoidal k (evalModule k A)).tensor)
    (MC.tensor.comp (comm k A)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (isEquivalence_pairPassTrans k A).choose_spec.1.some
    (isEquivalence_pairPassTrans k A).choose_spec.2.some

end FurtherProofs.EmergentFermions

end
