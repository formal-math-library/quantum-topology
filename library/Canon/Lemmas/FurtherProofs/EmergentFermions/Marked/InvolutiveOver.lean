/-
Involutive cells under involutive cells along a monoidal homomorphism.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Involutive
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellsOver

/-!
# Involutive cells along a monoidal homomorphism

Let half-braidings lie over one another along a monoidal homomorphism, and let an involution of the
one object lie over one of the other. Then the cells under involutive cells are involutive. If the
homomorphism is an equivalence on 1-morphisms, cells over commuting cells commute.

## Main results

* `FurtherProofs.EmergentFermions.CellAtOver.isInvolutive`
* `FurtherProofs.EmergentFermions.CellAtOver.cellsCommute_over`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions.CellAtOver

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'}

section Composite

variable {P P' P'' : D} {X X' X'' : B} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  {e'' : P'' ⟶ H.obj X''} {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'}
  {hD' : BraidFamily S' P'} {hA'' : BraidFamily S X''} {hD'' : BraidFamily S' P''}
  {sq : BraidSquares H e hA hD} {sq' : BraidSquares H e' hA' hD'}
  {sq'' : BraidSquares H e'' hA'' hD''} {f : P ⟶ P'} {g : P' ⟶ P''} {p : X ⟶ X'} {q : X' ⟶ X''}
  {nf : f ≫ e' ≅ e ≫ H.map p} {ng : g ≫ e'' ≅ e' ≫ H.map q}

/-- Cells over commuting cells commute. -/
theorem cellsCommute_over [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (he : Bicategory.IsEquivalence e) {nA : FamilySquares S hA} {nA' : FamilySquares S hA'}
    {nD : FamilySquares S' hD} {nD' : FamilySquares S' hD'} (hn : SquaresNatural sq nA nD)
    (hn' : SquaresNatural sq' nA' nD') {z w : D} {x y : B} {i : z ⟶ H.obj x} {j : w ⟶ H.obj y}
    (hi : Bicategory.IsEquivalence i) {u : z ⟶ w} {g : x ⟶ y} (n : u ≫ j ≅ i ≫ H.map g)
    {c : CellAt hD hD' f z} {c' : CellAt hD hD' f w} {d : CellAt hA hA' p x}
    {d' : CellAt hA hA' p y} (h : CellAtOver sq sq' nf i c d) (h' : CellAtOver sq sq' nf j c' d')
    (hc : CellsCommute nD nD' u c c') : CellsCommute nA nA' g d d' :=
  Pseudofunctor.OverCell.unique (isEquivalence_tensorEnd he hi)
    (overCell_cellNatLeft nf n hn hi h') (overCell_cellNatRight nf n hn' hi h) hc

/-- Composites of single cells lie under composites of single cells. -/
protected theorem compCellAt {z : D} {x : B} {i : z ⟶ H.obj x} {c : CellAt hD hD' f z}
    {c' : CellAt hD' hD'' g z} {d : CellAt hA hA' p x} {d' : CellAt hA' hA'' q x}
    (h : CellAtOver sq sq' nf i c d) (h' : CellAtOver sq' sq'' ng i c' d') :
    CellAtOver sq sq'' (H.toPseudofunctor.compOver nf ng) i (compCellAt c c') (compCellAt d d') :=
  ((overCell_rightComp nf ng i).whiskerRight _).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    (Pseudofunctor.OverCell.whiskerLeft _ h').comp <|
    (Pseudofunctor.OverCell.associator_inv _ _ _).comp <|
    (Pseudofunctor.OverCell.whiskerRight h _).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((overCell_leftComp nf ng i).inv.whiskerLeft _)

end Composite

variable {P : D} {X : B} {e : P ⟶ H.obj X} {hA : BraidFamily S X} {hD : BraidFamily S' P}
  {sq : BraidSquares H e hA hD} {f : P ⟶ P} {p : X ⟶ X} {nf : f ≫ e ≅ e ≫ H.map p}

/-- **Cells under involutive cells are involutive.** -/
theorem isInvolutive (he : Bicategory.IsEquivalence e) {μ : f ≫ f ≅ 𝟙 P} {ν : p ≫ p ≅ 𝟙 X}
    (hμ : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nf nf)
      (H.toPseudofunctor.idOver e) μ.hom ν.hom) {z : D} {x : B} {i : z ⟶ H.obj x}
    (hi : Bicategory.IsEquivalence i) {c : CellAt hD hD f z} {d : CellAt hA hA p x}
    (h : CellAtOver sq sq nf i c d) (hd : IsInvolutive ν d) : IsInvolutive μ c :=
  Pseudofunctor.OverCell.unique_under (isEquivalence_tensorEnd hi he)
    (((overCell_rightMap₂ hμ i).whiskerRight _).comp (cellsOver_idCell sq i hi))
    ((h.compCellAt h).comp ((overCell_leftMap₂ hμ i).whiskerLeft _)) hd

end FurtherProofs.EmergentFermions.CellAtOver
