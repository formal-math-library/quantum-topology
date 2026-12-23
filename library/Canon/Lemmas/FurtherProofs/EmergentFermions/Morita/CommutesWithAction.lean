/-
Endofunctors of a module 2-category as the commutant of the action.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionModifications
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ComparisonCriteria
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPassNatural

/-!
# Endofunctors as the commutant of the action

A transformation between the pseudofunctors of two endofunctors of a module 2-category is a module
transformation as soon as it commutes with the actions of the objects, by squares that are natural
in both variables and pasted at tensor products.

* `FurtherProofs.EmergentFermions.CommutesWithAction`: the condition on the squares.
* `FurtherProofs.EmergentFermions.CommutesWithAction.hom`: the module transformation.
* `FurtherProofs.EmergentFermions.CommutesWithAction.exchangeSquare_hom`: the actions of the
  objects exchange with it along the given squares.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {F G : LinearModuleEnd k A} {t : F.1.toPseudofunctor ⟶ G.1.toPseudofunctor}

section Comparison

variable (n : ∀ (c : C) (m : M),
  t.app (A.actObj c m) ≫ backApp G c m ≅ backApp F c m ≫ (A.actBy c).map (t.app m))

/-- The comparison given by the squares of a transformation with the actions of the objects. -/
def actionComparison (c : C) (m : M) :
    F.1.χApp c m ≫ t.app (A.actObj c m) ≅ A.actHom (𝟙 c) (t.app m) ≫ G.1.χApp c m :=
  (inverseSquare (isEquivalence_backApp F c m) (backCounit F c m) (backCounit G c m)
    (n c m)).symm

/-- The squares are inverse to the comparison. -/
theorem isInverseSquare_actionComparison (c : C) (m : M) :
    IsInverseSquare (backUnit F c m) (backUnit G c m) (actionComparison n c m).symm (n c m) :=
  (isInverseSquare_inverseSquare (isEquivalence_backApp F c m) (backCounit F c m) (backCounit G c m)
    (n c m)).swap (ε := (backUnit F c m).symm) (ε' := (backUnit G c m).symm)
    (isEquivalence_backApp F c m) (leftZigzag_backCounit F c m) (leftZigzag_backCounit G c m)

variable (t) in
/-- The action of a 1-morphism on a transformation, with the value at an identity. -/
theorem legsComm_actTrans_naturality {c c' : C} (f : c ⟶ c') (m : M) :
    LegsComm ((actTrans A f).naturality (t.app m)).symm (A.actNat (idNat f) (t.naturality (𝟙 m)))
      (A.actHomIso (Iso.refl f) (F.1.mapId m)).symm.hom
      (A.actHomIso (Iso.refl f) (G.1.mapId m)).symm.hom := by
  have e : ((actTrans A f).naturality (t.app m)).symm =
      A.actNat (idNat f) (idNat (t.app m)).symm :=
    (congrArg Iso.symm (actTrans_naturality A f (t.app m))).trans (A.actNat_symm _ _)
  have h := LegsComm.inv _ _ (actNat_legsComm₂ (B := A) (idNat f) (F.1.mapId m) (G.1.mapId m)
    (legsComm_naturality_id t m))
  exact e ▸ h

end Comparison

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- Squares of a transformation of endofunctors with the actions of the objects. -/
structure CommutesWithAction (t : F.1.toPseudofunctor ⟶ G.1.toPseudofunctor)
    (n : ∀ (c : C) (m : M), t.app (A.actObj c m) ≫ backApp G c m ≅
      backApp F c m ≫ (A.actBy c).map (t.app m)) : Prop where
  /-- The squares are natural in the object of the module. -/
  object (c : C) {m m' : M} (x : m ⟶ m') : SquareComm
    (pasteNat (t.naturality ((A.actBy c).map x)) (exchangeNat ((comm k A).obj c).1 G x))
    (pasteNat (exchangeNat ((comm k A).obj c).1 F x) ((A.actBy c).mapSquare (t.naturality x)))
    (n c m).hom (n c m').hom
  /-- The squares are natural in the acting object. -/
  action {c c' : C} (f : c ⟶ c') (m : M) : SquareComm
    (pasteNat (t.naturality ((actTrans A f).app m)) (actionSquare ((comm k A).map f).hom G m))
    (pasteNat (actionSquare ((comm k A).map f).hom F m)
      ((actTrans A f).naturality (t.app m)).symm)
    (n c m).hom (n c' m).hom
  /-- The square of a tensor product is pasted from those of the factors. -/
  tensor (a b : C) (m : M) : SquareComm
    (pasteNat (t.naturality ((pairTrans A a b).app m)) (actionSquare (pairPass k A a b).hom G m))
    (pasteNat (actionSquare (pairPass k A a b).hom F m)
      ((pairTrans A a b).naturality (t.app m)).symm)
    (pasteNat (n a (A.actObj b m)) ((A.actBy a).mapSquare (n b m))).hom
    (n (MC.tensorObj a b) m).hom

namespace CommutesWithAction

variable {n : ∀ (c : C) (m : M), t.app (A.actObj c m) ≫ backApp G c m ≅
  backApp F c m ≫ (A.actBy c).map (t.app m)}

theorem comparisonNatural (h : CommutesWithAction t n) :
    ComparisonNatural (F := F.1) (G := G.1) (t := t) (actionComparison n) := by
  refine comparisonNatural_of_single (F := F.1) (G := G.1) (fun c m m' x => ?_) fun {c c'} f m => ?_
  · have h₁ := IsInverseSquare.of_cube (B := M) (isEquivalence_backApp G c m')
      (isInverseSquare_actionComparison n c m) (isInverseSquare_actionComparison n c m')
      (isInverseSquare_backSquare F (𝟙 c) x) (isInverseSquare_backSquare G (𝟙 c) x) (h.object c x)
    exact SquareComm.inv (actionComparison n c m).symm (actionComparison n c m').symm
      ((congrArg (fun s => SquareComm (pasteNat s (G.1.χNat (𝟙 c) x)) _ _ _)
        (A.actBy_mapSquare c (t.naturality x))).mp h₁)
  · have h₁ := IsInverseSquare.of_cube (B := M) (isEquivalence_backApp G c' m)
      (isInverseSquare_actionComparison n c m) (isInverseSquare_actionComparison n c' m)
      (isInverseSquare_actPassComparison f F m) (isInverseSquare_actPassComparison f G m)
      (h.action f m)
    exact (SquareComm.inv (actionComparison n c m).symm (actionComparison n c' m).symm
      h₁).of_legsComm_iso (A.actHomIso (Iso.refl f) (F.1.mapId m)).symm (Iso.refl _)
      (((legsComm_passNat f F m).inv _ (Iso.refl _)).pasteNat (LegsComm.refl _))
      ((legsComm_actTrans_naturality t f m).pasteNat ((legsComm_passNat f G m).inv _ (Iso.refl _)))

theorem comparisonAssoc (h : CommutesWithAction t n) :
    ComparisonAssoc (F := F.1) (G := G.1) (t := t) (actionComparison n) := by
  refine comparisonAssoc_of_squareComm (F := F.1) (G := G.1) fun a b m => ?_
  have h₁ := IsInverseSquare.of_cube (B := M) (isEquivalence_backApp G (MC.tensorObj a b) m)
    (IsInverseSquare.paste ((isInverseSquare_actionComparison n b m).map (A.actBy a))
      (isInverseSquare_actionComparison n a (A.actObj b m)))
    (isInverseSquare_actionComparison n (MC.tensorObj a b) m)
    (isInverseSquare_pairPass F a b m) (isInverseSquare_pairPass G a b m) (h.tensor a b m)
  exact IsInverseSquare.of_cube (B := M)
    (Bicategory.isEquivalence_map G.1.toPseudofunctor ⟨A.assocApp a b m,
      ⟨(actCounit A a b m).symm⟩, ⟨(A.assocUnit a b m).symm⟩⟩)
    (isInverseSquare_liftCell F a b m) (isInverseSquare_liftCell G a b m)
    (isInverseSquare_assocInvIdNat A a b (t.app m))
    (isInverseSquare_naturality t (A.assocUnit a b m))
    (SquareComm.transpose (B := M) _ _ _ _ _ _ h₁)

/-- **A 1-morphism of endofunctors from its squares with the actions of the objects.** -/
def hom (h : CommutesWithAction t n) : F ⟶ G :=
  InducedBicategory.mkHom (transformationOfComparison t (actionComparison n)
    h.comparisonNatural h.comparisonAssoc)

/-- The action of an object exchanges with it along the given square. -/
theorem exchangeSquare_hom (h : CommutesWithAction t n) (c : C) (m : M) :
    exchangeSquare ((comm k A).obj c).1 h.hom m = n c m :=
  (isInverseSquare_exchangeSquare h.hom c m).unique (F.1.isEquivalence_χApp c m)
    (isInverseSquare_actionComparison n c m)

end CommutesWithAction

end FurtherProofs.EmergentFermions

end
