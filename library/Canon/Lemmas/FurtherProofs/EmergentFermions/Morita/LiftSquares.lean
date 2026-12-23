/-
1-morphisms between half-braided endofunctors over the endofunctors commute with the action.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CellsCommuteIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CommutesWithAction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpCellLaws

/-!
# 1-morphisms of the centre commute with the action

Half-braided endofunctors `X` and `X'` of a module 2-category are half-braided module 2-functors
over the endofunctors. A 1-morphism between the latter has cells with all module 2-functors over the
endofunctors, among them the actions of the objects. The squares of these cells are natural and
monoidal, so that the 1-morphism comes from a 1-morphism of endofunctors.

* `FurtherProofs.EmergentFermions.squareComm_cellSquare`,
  `FurtherProofs.EmergentFermions.cellSquare_tensorObj`: the squares of the cells.
* `FurtherProofs.EmergentFermions.commutesWithAction_lift`: the 1-morphism commutes with the
  action.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.OppEnd (cellSquare)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Squares

variable {P P' : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P'}

/-- The square of a cell is natural in the object. -/
theorem squareComm_squareAt {f : P ⟶ P'} {X : LinearModuleEnd k A} (γ : CellAt h h' f X) {m m' : M}
    (x : m ⟶ m') :
    SquareComm (pasteNat (f.hom.trans.naturality (X.1.map x)) ((h' X).hom.trans.naturality x))
      (pasteNat ((h X).hom.trans.naturality x)
        (X.1.toPseudofunctor.mapSquare (f.hom.trans.naturality x)))
      (squareAt k A γ m).hom (squareAt k A γ m').hom := by
  have hγ : SquareComm (C := M) _ _ (cellApp k A γ.hom m) (cellApp k A γ.hom m') :=
    γ.hom.hom.1.as.naturality x
  exact ((SquareComm.inv _ _ (squareComm_readRight k A f X x)).whiskerRight _).comp
    (hγ.comp ((squareComm_readLeft k A X f x).whiskerLeft _))

end Squares

variable {X X' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- The naturality of the half-braiding of an image is the square of the transformation. -/
theorem natSquare_sharpBraiding (X : HalfBraided (LinearModuleEnd.monoidal k A))
    {Y Y' : LinearModuleEnd k (evalModule k A)} (g : Y ⟶ Y') (m : M) :
    natSquare k (evalModule k A) (sharpBraiding X).squares g m = actionSquare g.hom X.obj m :=
  Iso.ext ((reads_eq_iff (core_readsSquare (Q := M) _ _
    (cellIso k (evalModule k A) (passNat X g) m)) (reads_passNat X g m)).1 rfl)

variable (φ : TwoHalfBraiding.Hom (sharpBraiding X) (sharpBraiding X'))

/-- The squares of a 1-morphism between images are natural in the module 2-functor. -/
theorem squareComm_cellSquare {Y Y' : LinearModuleEnd k (evalModule k A)} (g : Y ⟶ Y') (m : M) :
    SquareComm
      (pasteNat (φ.hom.hom.trans.naturality (g.hom.trans.app m)) (actionSquare g.hom X'.obj m))
      (pasteNat (actionSquare g.hom X.obj m) (g.hom.trans.naturality (φ.hom.hom.trans.app m)).symm)
      (cellSquare k (evalModule k A) φ.cell Y m).hom
      (cellSquare k (evalModule k A) φ.cell Y' m).hom := by
  rw [← natSquare_sharpBraiding, ← natSquare_sharpBraiding]
  exact (cellsCommute_iff k (evalModule k A) _ _ g (φ.cell Y) (φ.cell Y')).1 (φ.natural g) m

/-- The square at a composite is pasted from those of the factors. -/
theorem cellSquare_tensorObj (Y Y' : LinearModuleEnd k (evalModule k A)) (m : M) :
    cellSquare k (evalModule k A) φ.cell ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Y') m =
      pasteNat (cellSquare k (evalModule k A) φ.cell Y (Y'.1.obj m))
        (Y.1.toPseudofunctor.mapSquare (cellSquare k (evalModule k A) φ.cell Y' m)) := by
  have h := (cellMonoidal_iff k (evalModule k A) (passSplit X) (passSplit X') φ.cell).1
    φ.monoidal Y Y' m
  exact ((core_monoidalRefl_iff (Q := M) (splitIso_passSplit X Y Y' m)
    (splitIso_passSplit X' Y Y' m)).1 h).symm

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- The square of a 1-morphism of the centre with the action of an object. -/
def liftSquare (c : C) (m : M) :
    φ.hom.hom.trans.app (A.actObj c m) ≫ backApp X'.obj c m ≅
      backApp X.obj c m ≫ (A.actBy c).map (φ.hom.hom.trans.app m) :=
  OppEnd.cellSquare k (evalModule k A) φ.cell ((comm k A).obj c) m

/-- **A 1-morphism of the centre commutes with the action.** -/
theorem commutesWithAction_lift :
    CommutesWithAction (F := X.obj) (G := X'.obj) φ.hom.hom.trans (liftSquare φ) where
  object c _ _ x := squareComm_squareAt (φ.cell ((comm k A).obj c)) x
  action f m := squareComm_cellSquare φ ((comm k A).map f) m
  tensor a b m := by
    have h := squareComm_cellSquare φ (pairPass k A a b) m
    rw [cellSquare_tensorObj] at h
    exact h

end FurtherProofs.EmergentFermions

end
