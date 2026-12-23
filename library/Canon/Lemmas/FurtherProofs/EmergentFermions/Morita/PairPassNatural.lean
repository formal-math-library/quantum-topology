/-
Joining the actions of two objects is natural in the objects.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinLaw
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.JoinNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionCommutant
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPass

/-!
# Joining two actions is natural

Let `M` be a module 2-category over `C`. The comparison of the action of `b` followed by that of `a`
with the action of `a ⊗ b` is a module transformation over the endofunctors of `M`. It is natural in
`a` and `b`.

* `FurtherProofs.EmergentFermions.pairPass`: the comparison as a module transformation.
* `FurtherProofs.EmergentFermions.pairPassNat`: its naturality in the two objects.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M]

section Squares

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {A : ModuleTwoCategory MC M} (F : LinearModuleEnd k A)
  {P P' P'' : ModuleTwoFunctor (evalModule k A) (evalModule k A)} {m : M}

/-- The square of a composite of module transformations inverts the composite of the inverse
squares. -/
theorem isInverseSquare_compOver {θ : P ⟶ P'} {θ' : P' ⟶ P''}
    {e : P.obj (F.1.obj m) ⟶ F.1.obj (P.obj m)} {e' : P'.obj (F.1.obj m) ⟶ F.1.obj (P'.obj m)}
    {e'' : P''.obj (F.1.obj m) ⟶ F.1.obj (P''.obj m)}
    {η : 𝟙 _ ≅ e ≫ P.χApp F m} {η' : 𝟙 _ ≅ e' ≫ P'.χApp F m} {η'' : 𝟙 _ ≅ e'' ≫ P''.χApp F m}
    {n : θ.trans.app (F.1.obj m) ≫ e' ≅ e ≫ F.1.map (θ.trans.app m)}
    {n' : θ'.trans.app (F.1.obj m) ≫ e'' ≅ e' ≫ F.1.map (θ'.trans.app m)}
    (h : IsInverseSquare η η' n (actionSquare θ F m))
    (h' : IsInverseSquare η' η'' n' (actionSquare θ' F m)) :
    IsInverseSquare η η'' (F.1.toPseudofunctor.compOver n n') (actionSquare (θ ≫ θ') F m) :=
  isInverseSquare_changeLegs (Q := M) (h.vPaste h') (σ := Iso.refl _)
    (τ := (F.1.mapComp (θ.trans.app m) (θ'.trans.app m)).symm)
    (Pseudofunctor.OverCell.compOver_legsComm n n')
    (LegsComm.inv (F.1.mapComp _ _) (Iso.refl _) (actionSquare_comp θ θ' F m))

/-- The inverse of the square of a module transformation followed by the action of an object. -/
theorem isInverseSquare_postTransformation (a : C) {θ : P ⟶ P'}
    {e : P.obj (F.1.obj m) ⟶ F.1.obj (P.obj m)} {e' : P'.obj (F.1.obj m) ⟶ F.1.obj (P'.obj m)}
    {η : 𝟙 _ ≅ e ≫ P.χApp F m} {η' : 𝟙 _ ≅ e' ≫ P'.χApp F m}
    {n : θ.trans.app (F.1.obj m) ≫ e' ≅ e ≫ F.1.map (θ.trans.app m)}
    (h : IsInverseSquare η η' n (actionSquare θ F m)) :
    IsInverseSquare
      (pasteUnit ((A.actBy a).mapUnitIso η) (backUnit F a (P.obj m)))
      (pasteUnit ((A.actBy a).mapUnitIso η') (backUnit F a (P'.obj m)))
      (actSquare F.1 (𝟙 a) n)
      (actionSquare (ModuleTwoFunctor.postTransformation θ (actPassFunctor k A a)) F m) := by
  rw [actionSquare_post]
  have h₁ := IsInverseSquare.paste (h.map (A.actBy a))
    (isInverseSquare_backSquare F (𝟙 a) (θ.trans.app m))
  rw [ModuleTwoCategory.actBy_mapSquare A a n] at h₁
  exact h₁

/-- The inverse of the square of a module functor followed by the action of a 1-morphism. -/
theorem isInverseSquare_preTransformation {c c' : C} (f : c ⟶ c')
    {e : P.obj (F.1.obj m) ⟶ F.1.obj (P.obj m)} (η : 𝟙 _ ≅ e ≫ P.χApp F m) :
    IsInverseSquare
      (pasteUnit ((A.actBy c).mapUnitIso η) (backUnit F c (P.obj m)))
      (pasteUnit ((A.actBy c').mapUnitIso η) (backUnit F c' (P.obj m)))
      (actSquare F.1 f (F.1.toPseudofunctor.idOver e))
      (actionSquare (ModuleTwoFunctor.preTransformation P (actPassMap f)) F m) := by
  have e₁ : ((actTrans A f).naturality e).symm = A.actNat (idNat f) (idNat e).symm :=
    (congrArg Iso.symm (actTrans_naturality A f e)).trans (A.actNat_symm _ _)
  rw [actionSquare_pre, actSquare_idOver, ← e₁]
  exact IsInverseSquare.paste (isInverseSquare_naturality (actTrans A f) η)
    (isInverseSquare_actPassComparison f F (P.obj m))

end Squares

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  (A : ModuleTwoCategory MC M) [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [A.IsLinear k]

/-- Joining two actions, as a module transformation over the endofunctors. -/
def pairPass (a b : C) : (OppEnd.monoidal k (evalModule k A)).tensorObj ((comm k A).obj a)
    ((comm k A).obj b) ⟶ (comm k A).obj (MC.tensorObj a b) :=
  InducedBicategory.mkHom (transformationOfComparison
    (F := (actPassFunctor k A b).comp (actPassFunctor k A a))
    (G := actPassFunctor k A (MC.tensorObj a b)) (pairTrans A a b)
    (fun F m => pairPassComparison F a b m) (pairPassComparison_natural a b)
    (pairPassComparison_assoc a b))

variable {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') (F : LinearModuleEnd k A) (m : M)

/-- The inverse of the square of two 1-morphisms acting in succession, joined afterwards. -/
theorem isInverseSquare_pairPassAfter :
    IsInverseSquare
      (pasteUnit ((A.actBy a).mapUnitIso (backUnit F b m)) (backUnit F a (A.actObj b m)))
      (backUnit F (MC.tensorObj a' b') m)
      (F.1.toPseudofunctor.compOver
        (F.1.toPseudofunctor.compOver (actSquare F.1 (𝟙 a) (FarTopology.Fusion.passNat F.1 g m))
          (actSquare F.1 f (F.1.toPseudofunctor.idOver (F.1.χApp b' m))))
        (liftCell F.1 a' b' m))
      (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom ((comm k A).map f)
        ((comm k A).map g) ≫ pairPass k A a' b').hom F m) :=
  isInverseSquare_compOver (θ := ModuleTwoFunctor.hcompTransformation (actPassMap g) (actPassMap f))
    (θ' := (pairPass k A a' b').hom) F
    (isInverseSquare_compOver
      (θ := ModuleTwoFunctor.postTransformation (actPassMap g) (actPassFunctor k A a))
      (θ' := ModuleTwoFunctor.preTransformation (actPassFunctor k A b') (actPassMap f)) F
      (isInverseSquare_postTransformation (θ := actPassMap g) F a
        (isInverseSquare_actPassComparison g F m))
      (isInverseSquare_preTransformation (P := actPassFunctor k A b') F f (backUnit F b' m)))
    (isInverseSquare_pairPass F a' b' m)

/-- The inverse of the square of two actions joined before their 1-morphisms act. -/
theorem isInverseSquare_pairPassBefore :
    IsInverseSquare
      (pasteUnit ((A.actBy a).mapUnitIso (backUnit F b m)) (backUnit F a (A.actObj b m)))
      (backUnit F (MC.tensorObj a' b') m)
      (F.1.toPseudofunctor.compOver (liftCell F.1 a b m)
        (FarTopology.Fusion.passNat F.1 (MC.tensorHom f g) m))
      (actionSquare (pairPass k A a b ≫ (comm k A).map (MC.tensorHom f g)).hom F m) :=
  isInverseSquare_compOver (θ := (pairPass k A a b).hom) (θ' := actPassMap (MC.tensorHom f g)) F
    (isInverseSquare_pairPass F a b m) (isInverseSquare_actPassComparison (MC.tensorHom f g) F m)

/-- **Joining two actions is natural in the objects.** -/
def pairPassNat :
    (OppEnd.monoidal k (evalModule k A)).tensorHom ((comm k A).map f) ((comm k A).map g) ≫
        pairPass k A a' b' ≅
      pairPass k A a b ≫ (comm k A).map (MC.tensorHom f g) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m => joinNat A f g m) fun {m m'} z => by
      exact squareComm_joinNat A f g z)
    ((isModuleModification_iff _).2 fun F m => IsInverseSquare.legs (isEquivalence_pairEnd F a b m)
      (isInverseSquare_pairPassAfter k A f g F m) (isInverseSquare_pairPassBefore k A f g F m)
      (overCell_joinNat F.1 f g m)))

end FurtherProofs.EmergentFermions

end
