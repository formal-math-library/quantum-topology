/-
Half-braiding data over half-braiding data along a monoidal homomorphism.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverPentagon

/-!
# Families of braidings over families of braidings

Let `e : P ⟶ H X` be an end.  A family of braidings of `X` lies over one of `P` by squares
(`BraidSquares`), one along each 1-cell `z ⟶ H x`; naturality squares, monoidality cells and cells
over 1-cells lie over one another when they correspond under these squares (`SquaresNatural`,
`SquaresMonoidal`, `CellsOver`).  The operations on half-braidings preserve these relations.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

section Defs

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S}
  {U' : TensorUnit S'} (H : MonoidalHomomorphismData U U')

/-- Squares that put a family of braidings of `X` over one of `P`. -/
abbrev BraidSquares {P : M'} {X : M} (e : P ⟶ H.obj X) (hA : BraidFamily S X)
    (hD : BraidFamily S' P) :=
  ∀ ⦃z : M'⦄ ⦃x : M⦄ (i : z ⟶ H.obj x),
    hD z ≫ H.tensorEnd i e ≅ H.tensorEnd e i ≫ H.map (hA x)

variable {H}

/-- Naturality squares lie over naturality squares. -/
def SquaresNatural {P : M'} {X : M} {e : P ⟶ H.obj X} {hA : BraidFamily S X}
    {hD : BraidFamily S' P} (sq : BraidSquares H e hA hD) (nA : FamilySquares S hA)
    (nD : FamilySquares S' hD) : Prop :=
  ∀ ⦃z z' : M'⦄ ⦃x x' : M⦄ (i : z ⟶ H.obj x) (i' : z' ⟶ H.obj x'),
    Bicategory.IsEquivalence i → ∀ ⦃u : z ⟶ z'⦄ ⦃g : x ⟶ x'⦄ (n : u ≫ i' ≅ i ≫ H.map g),
      H.toPseudofunctor.OverCell
        (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver e) n) (sq i'))
        (H.toPseudofunctor.compOver (sq i) (H.tensorSquare n (H.toPseudofunctor.idOver e)))
        (nD u).hom (nA g).hom

/-- Monoidality cells lie over monoidality cells. -/
def SquaresMonoidal {P : M'} {X : M} {e : P ⟶ H.obj X} {hA : BraidFamily S X}
    {hD : BraidFamily S' P} (sq : BraidSquares H e hA hD)
    (RA : ∀ x y, MonoidalityCell S hA x y) (RD : ∀ z w, MonoidalityCell S' hD z w) : Prop :=
  ∀ ⦃z w : M'⦄ ⦃x y : M⦄ (i : z ⟶ H.obj x) (j : w ⟶ H.obj y),
    Bicategory.IsEquivalence i → Bicategory.IsEquivalence j →
      H.toPseudofunctor.OverCell
        (H.toPseudofunctor.compOver (H.ωSquareAt e i j)
          (H.toPseudofunctor.compOver (sq (H.tensorEnd i j)) (H.ωSquareAt i j e)))
        (H.toPseudofunctor.compOver (H.tensorSquare (sq i) (H.toPseudofunctor.idOver j))
          (H.toPseudofunctor.compOver (H.ωSquareAt i e j)
            (H.tensorSquare (H.toPseudofunctor.idOver i) (sq j))))
        (RD z w).hom (RA x y).hom

/-- Cells over a 1-cell lie over cells over a 1-cell. -/
def CellsOver {P P' : M'} {X X' : M} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
    {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'}
    {hD' : BraidFamily S' P'} (sq : BraidSquares H e hA hD) (sq' : BraidSquares H e' hA' hD')
    {f : P ⟶ P'} {p : X ⟶ X'} (nf : f ≫ e' ≅ e ≫ H.map p) (γA : CellOver S hA hA' p)
    (γD : CellOver S' hD hD' f) : Prop :=
  ∀ ⦃z : M'⦄ ⦃x : M⦄ (i : z ⟶ H.obj x), Bicategory.IsEquivalence i →
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i)) (sq' i))
      (H.toPseudofunctor.compOver (sq i) (H.tensorSquare (H.toPseudofunctor.idOver i) nf))
      (γD z).hom (γA x).hom

variable {P P' P'' Q : M'} {X X' X'' Y : M} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  {e'' : P'' ⟶ H.obj X''}

/-- A 2-cell tensored with an identity on the right lies over one. -/
theorem overCell_rightMap₂ {f g : P ⟶ P'} {p q : X ⟶ X'} {nf : f ≫ e' ≅ e ≫ H.map p}
    {ng : g ≫ e' ≅ e ≫ H.map q} {t : f ⟶ g} {s : p ⟶ q}
    (h : H.toPseudofunctor.OverCell nf ng t s) (i : Q ⟶ H.obj Y) :
    H.toPseudofunctor.OverCell (H.tensorSquare nf (H.toPseudofunctor.idOver i))
      (H.tensorSquare ng (H.toPseudofunctor.idOver i)) (rightMap₂ (S := S') t Q)
      (rightMap₂ (S := S) s Y) :=
  overCell_tensor h (Pseudofunctor.OverCell.refl _)

/-- A 2-cell tensored with an identity on the left lies over one. -/
theorem overCell_leftMap₂ {f g : P ⟶ P'} {p q : X ⟶ X'} {nf : f ≫ e' ≅ e ≫ H.map p}
    {ng : g ≫ e' ≅ e ≫ H.map q} {t : f ⟶ g} {s : p ⟶ q}
    (h : H.toPseudofunctor.OverCell nf ng t s) (i : Q ⟶ H.obj Y) :
    H.toPseudofunctor.OverCell (H.tensorSquare (H.toPseudofunctor.idOver i) nf)
      (H.tensorSquare (H.toPseudofunctor.idOver i) ng) (leftMap₂ (S := S') Q t)
      (leftMap₂ (S := S) Y s) :=
  overCell_tensor (Pseudofunctor.OverCell.refl _) h

variable {f : P ⟶ P'} {g : P' ⟶ P''} {p : X ⟶ X'} {q : X' ⟶ X''}

/-- A composite tensored with an identity on the right splits over one. -/
theorem overCell_rightComp (nf : f ≫ e' ≅ e ≫ H.map p) (ng : g ≫ e'' ≅ e' ≫ H.map q)
    (i : Q ⟶ H.obj Y) :
    H.toPseudofunctor.OverCell
      (H.tensorSquare (H.toPseudofunctor.compOver nf ng) (H.toPseudofunctor.idOver i))
      (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i))
        (H.tensorSquare ng (H.toPseudofunctor.idOver i)))
      (rightComp (S := S') f g Q).hom (rightComp (S := S) p q Y).hom :=
  (overCell_tensor (Pseudofunctor.OverCell.refl _)
    (Pseudofunctor.OverCell.leftUnitor_inv _)).comp (overCell_tensorator_inv _ _ _ _)

/-- A composite tensored with an identity on the left splits over one. -/
theorem overCell_leftComp (nf : f ≫ e' ≅ e ≫ H.map p) (ng : g ≫ e'' ≅ e' ≫ H.map q)
    (i : Q ⟶ H.obj Y) :
    H.toPseudofunctor.OverCell
      (H.tensorSquare (H.toPseudofunctor.idOver i) (H.toPseudofunctor.compOver nf ng))
      (H.toPseudofunctor.compOver (H.tensorSquare (H.toPseudofunctor.idOver i) nf)
        (H.tensorSquare (H.toPseudofunctor.idOver i) ng))
      (leftComp (S := S') Q f g).hom (leftComp (S := S) Y p q).hom :=
  (overCell_tensor (Pseudofunctor.OverCell.rightUnitor_inv _)
    (Pseudofunctor.OverCell.refl _)).comp (overCell_tensorator_inv _ _ _ _)

variable {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'}
  {hD' : BraidFamily S' P'} {hA'' : BraidFamily S X''} {hD'' : BraidFamily S' P''}
  {sq : BraidSquares H e hA hD} {sq' : BraidSquares H e' hA' hD'}
  {sq'' : BraidSquares H e'' hA'' hD''}

/-- Identity cells lie over identity cells. -/
theorem cellsOver_idCell (sq : BraidSquares H e hA hD) :
    CellsOver sq sq (H.toPseudofunctor.idOver e) (idCell hA) (idCell hD) :=
  fun _ _ _ _ => (overCell_tensorIdIso.whiskerRight _).comp <|
    (Pseudofunctor.OverCell.leftUnitor_hom _).comp <|
    (Pseudofunctor.OverCell.rightUnitor_inv _).comp (overCell_tensorIdIso_inv.whiskerLeft _)

/-- Composite cells lie over composite cells. -/
theorem CellsOver.compCell {nf : f ≫ e' ≅ e ≫ H.map p} {ng : g ≫ e'' ≅ e' ≫ H.map q}
    {γA : CellOver S hA hA' p} {γD : CellOver S' hD hD' f} {δA : CellOver S hA' hA'' q}
    {δD : CellOver S' hD' hD'' g} (h : CellsOver sq sq' nf γA γD)
    (h' : CellsOver sq' sq'' ng δA δD) :
    CellsOver sq sq'' (H.toPseudofunctor.compOver nf ng) (HigherFusion.compCell γA δA)
      (HigherFusion.compCell γD δD) :=
  fun _ _ i hi => ((overCell_rightComp nf ng i).whiskerRight _).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <| ((h' i hi).whiskerLeft _).comp <|
    (Pseudofunctor.OverCell.associator_inv _ _ _).comp <| ((h i hi).whiskerRight _).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((overCell_leftComp nf ng i).inv.whiskerLeft _)

/-- The cell at a tensor product lies over the cell at a tensor product. -/
theorem CellsOver.cellAtTensor {nf : f ≫ e' ≅ e ≫ H.map p} {γA : CellOver S hA hA' p}
    {γD : CellOver S' hD hD' f} (h : CellsOver sq sq' nf γA γD) {z w : M'} {x y : M}
    {i : z ⟶ H.obj x} {j : w ⟶ H.obj y}
    (he : Bicategory.IsEquivalence (H.tensorEnd i j)) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare nf
          (H.tensorSquare (H.toPseudofunctor.idOver i) (H.toPseudofunctor.idOver j)))
        (sq' (H.tensorEnd i j)))
      (H.toPseudofunctor.compOver (sq (H.tensorEnd i j))
        (H.tensorSquare
          (H.tensorSquare (H.toPseudofunctor.idOver i) (H.toPseudofunctor.idOver j)) nf))
      (HigherFusion.cellAtTensor γD z w).hom (HigherFusion.cellAtTensor γA x y).hom :=
  ((overCell_tensor (Pseudofunctor.OverCell.refl _) overCell_tensorIdIso).whiskerRight _).comp <|
    (h _ he).comp
      ((overCell_tensor overCell_tensorIdIso_inv (Pseudofunctor.OverCell.refl _)).whiskerLeft _)

/-- The square of a braiding at two 1-cells lies over one. -/
theorem overCell_crossSquare {nf : f ≫ e' ≅ e ≫ H.map p} {γA : CellOver S hA hA' p}
    {γD : CellOver S' hD hD' f} (hγ : CellsOver sq sq' nf γA γD) {nA : FamilySquares S hA}
    {nD : FamilySquares S' hD} (hn : SquaresNatural sq nA nD) {z z' : M'} {x x' : M}
    {i : z ⟶ H.obj x} {i' : z' ⟶ H.obj x'} (hi : Bicategory.IsEquivalence i)
    (hi' : Bicategory.IsEquivalence i') {u : z ⟶ z'} {u₀ : x ⟶ x'}
    (n : u ≫ i' ≅ i ≫ H.map u₀) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nf n) (sq' i'))
      (H.toPseudofunctor.compOver (sq i) (H.tensorSquare n nf))
      (crossSquare nD γD u).hom (crossSquare nA γA u₀).hom :=
  (((overCell_tensor (Pseudofunctor.OverCell.leftUnitor_inv _)
      (Pseudofunctor.OverCell.rightUnitor_inv _)).comp
        (overCell_tensorator_inv _ _ _ _)).whiskerRight _).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <| ((hγ i' hi').whiskerLeft _).comp <|
    (Pseudofunctor.OverCell.associator_inv _ _ _).comp <| ((hn i i' hi n).whiskerRight _).comp <|
    (Pseudofunctor.OverCell.associator_hom _ _ _).comp <|
    ((overCell_tensorator _ _ _ _).comp (overCell_tensor (Pseudofunctor.OverCell.rightUnitor_hom _)
      (Pseudofunctor.OverCell.leftUnitor_hom _))).whiskerLeft _

end Defs

end HigherFusion
