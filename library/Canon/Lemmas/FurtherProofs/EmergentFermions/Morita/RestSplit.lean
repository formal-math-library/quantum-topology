/-
Passing a composite of two endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Pass
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestNatural

/-!
# The restored half-braiding at composites

Let `X` be a half-braided object among the endofunctors over the endofunctors of a module
2-category. The endofunctor restored from `X` passes a composite of two endofunctors in the way in
which it passes them one after the other.

* `FurtherProofs.EmergentFermions.squareComm_restSplit`: the exchanged squares are pasted at
  composites.
* `FurtherProofs.EmergentFermions.restSplit`: passing a composite.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {E : Type u₁} [Bicategory.{w₁, v₁} E]

/-- Replacing the ends of an inverted square changes the legs of the square. -/
theorem core_invertReplaced {a b c d b' c' : E} {v : a ⟶ d} {l' : d ⟶ c'} {r' r₀' : c' ⟶ b'}
    {e' : d ⟶ b'} {l l₀ : a ⟶ c} {r : c ⟶ b} {e : a ⟶ b} {p : b ⟶ b'}
    (S : l₀ ≫ r ≫ p ≅ (v ≫ l') ≫ r₀') (s : e ≅ l ≫ r) (κ : l ≅ l₀) (s' : e' ≅ l' ≫ r')
    (κ' : r' ≅ r₀') :
    LegsComm S (invertSquare (conjSquare (whiskerLeftIso v (s' ≪≫ whiskerLeftIso l' κ') ≪≫
      (α_ _ _ _).symm ≪≫ S.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (s ≪≫ whiskerRightIso κ r).symm p) s s')) κ.symm.hom κ'.symm.hom := by
  simp [LegsComm, invertSquare, conjSquare]

/-- Padding an isomorphism and leaving the padding out. -/
theorem core_padCancel {x y : E} {f f' g g' : x ⟶ y} (a : f' ≅ f) (s : f ≅ g) (b : g' ≅ g) :
    a.symm ≪≫ (a ≪≫ s ≪≫ b.symm) ≪≫ b = s := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A))) (G H : LinearModuleEnd k A)

/-- The square of the half-braiding with the action is the exchanged square of passing. -/
theorem legsComm_restSquare (c : C) (m : M) :
    LegsComm (actionSquare (X.braiding.app ((comm k A).obj c)).hom G m)
      (invertSquare (E := M) (exchangedSquare ((comm k A).obj c).1 (restPass X G) m))
      (G.1.map₂Iso (backCross X c m)).symm.hom (backCross X c (G.1.obj m)).symm.hom := by
  unfold exchangedSquare
  rw [exchangeSquare_restPass]
  exact core_invertReplaced (E := M) _ _ _ _ _

/-- The exchanged squares of passing are pasted at a composite. -/
theorem squareComm_restSplit (c : C) (m : M) :
    SquareComm
      (invertSquare (E := M) (exchangedSquare ((comm k A).obj c).1
        (restPass X ((OppEnd.monoidal k A).tensorObj G H)) m))
      (pasteNat
        (G.1.toPseudofunctor.mapSquare
          (invertSquare (E := M) (exchangedSquare ((comm k A).obj c).1 (restPass X H) m)))
        (invertSquare (E := M)
          (exchangedSquare ((comm k A).obj c).1 (restPass X G) (H.1.obj m))))
      (exchangeSplit (((comm k A).obj c).1.comp X.obj.1) G H m).hom
      (exchangeSplit (X.obj.1.comp ((comm k A).obj c).1) G H m).hom :=
  SquareComm.of_legsComm_iso (B := M) _ _
    (legsComm_restSquare X ((OppEnd.monoidal k A).tensorObj G H) c m)
    (LegsComm.pasteNat (G.1.toPseudofunctor.mapSquare_legsComm (legsComm_restSquare X H c m))
      (legsComm_restSquare X G c (H.1.obj m)))
    (actionSquare_split (X.braiding.app ((comm k A).obj c)).hom G H m)

/-- Passing a composite of two endofunctors, at an object. -/
def restSplitApp (m : M) :
    ((LinearModuleEnd.monoidal k A).assocApp (restObj X) G H ≫
        restPass X ((LinearModuleEnd.monoidal k A).tensorObj G H) ≫
        (LinearModuleEnd.monoidal k A).assocApp G H (restObj X)).hom.trans.app m ≅
      ((LinearModuleEnd.monoidal k A).tensorHom (restPass X G) (𝟙 H) ≫
        (LinearModuleEnd.monoidal k A).assocApp G (restObj X) H ≫
        (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) (restPass X H)).hom.trans.app m :=
  (λ_ _ ≪≫ ρ_ _) ≪≫ exchangeSplit X.obj.1 H G m ≪≫
    (readComp (OppEnd.readLeft k A H (restPass X G) m)
      (λ_ _ ≪≫ OppEnd.readRight k A (restPass X H) G m)).symm

/-- The comparison is natural in the object. -/
theorem restSplitApp_naturality {m m' : M} (x : m ⟶ m') :
    SquareComm
      (((LinearModuleEnd.monoidal k A).assocApp (restObj X) G H ≫
        restPass X ((LinearModuleEnd.monoidal k A).tensorObj G H) ≫
        (LinearModuleEnd.monoidal k A).assocApp G H (restObj X)).hom.trans.naturality x)
      (((LinearModuleEnd.monoidal k A).tensorHom (restPass X G) (𝟙 H) ≫
        (LinearModuleEnd.monoidal k A).assocApp G (restObj X) H ≫
        (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) (restPass X H)).hom.trans.naturality x)
      (restSplitApp X G H m).hom (restSplitApp X G H m').hom :=
  ((SquareComm.leftUnitor_hom (C := M) _).comp (SquareComm.rightUnitor_hom (C := M) _)).comp
    ((exchangeSplit_naturality X.obj.1 H G x).comp (SquareComm.inv _ _
      (core_squareComp (squareComm_readLeft k A H (restPass X G) x)
        ((SquareComm.leftUnitor_hom (C := M) _).comp
          (squareComm_readRight k A (restPass X H) G x)))))

/-- The comparison, without identities and tensor products, splits the exchange. -/
theorem splitPass_restSplitApp (m : M) :
    splitPass (P := restObj X) (G := H) (H := G)
      (restPass X ((LinearModuleEnd.monoidal k A).tensorObj G H)) (restPass X H) (restPass X G)
      (restSplitApp X G H m) = exchangeSplit X.obj.1 H G m :=
  core_padCancel (E := M) _ _ _

/-- The comparison commutes with the actions of the objects. -/
theorem restSplitApp_action (c : C) (m : M) :
    OverCell (F := A.actBy c)
      (exchangeSquare ((comm k A).obj c).1
        ((LinearModuleEnd.monoidal k A).assocApp (restObj X) G H ≫
          restPass X ((LinearModuleEnd.monoidal k A).tensorObj G H) ≫
          (LinearModuleEnd.monoidal k A).assocApp G H (restObj X)) m)
      (exchangeSquare ((comm k A).obj c).1
        ((LinearModuleEnd.monoidal k A).tensorHom (restPass X G) (𝟙 H) ≫
          (LinearModuleEnd.monoidal k A).assocApp G (restObj X) H ≫
          (LinearModuleEnd.monoidal k A).tensorHom (𝟙 G) (restPass X H)) m)
      (restSplitApp X G H (A.actObj c m)).hom (restSplitApp X G H m).hom := by
  have h := squareComm_restSplit X H G c m
  rw [exchangeSplit_composite, exchangeSplit_composite] at h
  refine (overCell_splitPass_iff (P := restObj X) ((comm k A).obj c).1 (G := H) (H := G)
    (restPass X ((LinearModuleEnd.monoidal k A).tensorObj G H)) (restPass X H) (restPass X G)
    (restSplitApp X G H (A.actObj c m)) (restSplitApp X G H m)).2 (LegsComm.of_eq
      ((core_passAssociative_iff (D := M) (E := M) (Y := A.actBy c) (G := H.1.toPseudofunctor)
        (F := X.obj.1.toPseudofunctor) _ _ _ _ _ _ _ _ _).2 h) ?_ ?_)
  · exact congrArg Iso.hom (splitPass_restSplitApp X G H (A.actObj c m)).symm
  · exact congrArg (fun i ↦ (A.actBy c).map₂ i.hom) (splitPass_restSplitApp X G H m).symm

/-- **Passing a composite of two endofunctors.** -/
def restSplit : MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator
    (fun G ↦ restPass X G) G H :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ restSplitApp X G H m)
      fun x ↦ restSplitApp_naturality X G H x)
    ((isModuleModification_iff_exchangeSquare _).2 fun c m ↦ restSplitApp_action X G H c m))

end FurtherProofs.EmergentFermions

end
