/-
The cells over 1-morphisms of half-braided endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangePseudofunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpBraiding

/-!
# Cells over 1-morphisms of half-braided endofunctors

The half-braided endofunctors of a module 2-category `M` act on `M` over the endofunctors, and they
pass every module 2-functor `Y` over the endofunctors. For a 1-morphism `f : X ⟶ X'` of half-braided
endofunctors the two ways from `X (Y m)` to `Y (X' m)` are isomorphic, by the exchange of `Y` with
`f`. These isomorphisms are module modifications: the exchange of `Y` lies over the cells of `f`.

* `FurtherProofs.EmergentFermions.overCell_sharpHomSquare`: the exchange with the cells of `f`.
* `FurtherProofs.EmergentFermions.sharpCell`: the cells over `f`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {X X' : HalfBraided (LinearModuleEnd.monoidal k A)} (f : X ⟶ X')

/-- The exchange of a module 2-functor lies over the cell of a 1-morphism of half-braided
endofunctors. -/
theorem overCell_sharpHomSquare (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    (G : LinearModuleEnd k A) (m : M) :
    Y.toPseudofunctor.OverCell
      (Y.toPseudofunctor.compOver (exchangeImage Y G
        (exchangeSquare Y (TwoHalfBraiding.Hom.hom f) m)) (passedSquare X' Y G m))
      (Y.toPseudofunctor.compOver (passedSquare X Y G m)
        (exchangeAt Y (TwoHalfBraiding.Hom.hom f) (Y.χApp G m)))
      (sharpHomSquare f G (Y.obj m)).hom (sharpHomSquare f G m).hom :=
  (overCell_exchange_iff _ Y G m (reads_sharpHomSquare f G (Y.obj m))
    (reads_sharpHomSquare f G m)).1 (exchangeSquare_map₂ Y (TwoHalfBraiding.Hom.cell f G).hom m)

/-- The square of the image of a 1-morphism of half-braided endofunctors. -/
theorem actionSquare_sharpMap (G : LinearModuleEnd k A) (m : M) :
    actionSquare (sharp.map f).hom G m = sharpHomSquare f G m :=
  comparisonSquare_sharpComparison f G m

variable (Y : LinearModuleEnd k (evalModule k A))

/-- The cells over the image of a 1-morphism, at an object. -/
def sharpCellApp (m : M) :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map f) (𝟙 Y) ≫
        passMap X' Y).hom.trans.app m ≅
      (passMap X Y ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) (sharp.map f)).hom.trans.app m :=
  passCellApp Y (exchangeSquare Y.1 (TwoHalfBraiding.Hom.hom f) m)

/-- The cells are natural in the object. -/
theorem sharpCellApp_natural {m m' : M} (x : m ⟶ m') :
    SquareComm (((OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map f) (𝟙 Y) ≫
        passMap X' Y).hom.trans.naturality x)
      ((passMap X Y ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) (sharp.map f)).hom.trans.naturality x)
      (sharpCellApp f Y m).hom (sharpCellApp f Y m').hom := by
  have h := SquareComm.inv (exchangeSquare Y.1 (TwoHalfBraiding.Hom.hom f) m).symm
    (exchangeSquare Y.1 (TwoHalfBraiding.Hom.hom f) m').symm ((core_overSquare_iff
      (F := Y.1.toPseudofunctor)).1 (exchangeSquare_naturality Y.1 (TwoHalfBraiding.Hom.hom f) x))
  exact ((squareComm_readRight k (evalModule k A) (sharp.map f) Y x).whiskerRight _).comp
    (h.comp ((SquareComm.inv _ _ (squareComm_readLeft k (evalModule k A) Y
      (sharp.map f) x)).whiskerLeft _))

/-- The cells make a module modification. -/
theorem sharpCellApp_module (G : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (sharp.map f) (𝟙 Y) ≫
        passMap X' Y).hom G m)
      (actionSquare (passMap X Y ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 Y) (sharp.map f)).hom G m)
      (G.1.map₂ (sharpCellApp f Y m).hom) (sharpCellApp f Y (G.1.obj m)).hom :=
  (passCellApp_module_iff Y _ _ (actionSquare_sharpMap f G (Y.1.obj m))
    (actionSquare_sharpMap f G m)).2 (overCell_sharpHomSquare f Y.1 G m)

/-- **The cells over the image of a 1-morphism of half-braided endofunctors.** -/
def sharpCell : CellOver (OppEnd.monoidal k (evalModule k A)).toTensorAssociator
    (sharpBraiding X).app (sharpBraiding X').app (sharp.map f) := fun Y ↦
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ sharpCellApp f Y m)
      fun x ↦ sharpCellApp_natural f Y x)
    ((isModuleModification_iff _).2 (sharpCellApp_module f Y)))

end FurtherProofs.EmergentFermions

end
