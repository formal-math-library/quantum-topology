/-
Morphisms of half-braidings pushed forward along a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.Push

/-!
# Cells of morphisms under cells of morphisms

Families of braidings lie over families of braidings.  Natural and monoidal cells over `p` have
unique cells under them under each 1-cell over which `p` lies, and these are natural and monoidal
(`cellNatural_pushCell`, `cellMonoidal_pushCell`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id M'))
  {P P' : M'} {X X' : M} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  (he' : Bicategory.IsEquivalence e')
  {hA : BraidFamily MB.toTensorAssociator X} {hA' : BraidFamily MB.toTensorAssociator X'}
  {hD : BraidFamily MB'.toTensorAssociator P} {hD' : BraidFamily MB'.toTensorAssociator P'}
  (sq : BraidSquares H e hA hD) (sq' : BraidSquares H e' hA' hD') {f : P ⟶ P'} {p : X ⟶ X'}
  (nf : f ≫ e' ≅ e ≫ H.map p) (γ : CellOver MB.toTensorAssociator hA hA' p)

/-- The cell under a cell at a chosen object. -/
def pushCell : CellOver MB'.toTensorAssociator hD hD' f := fun z =>
  Pseudofunctor.under₂Iso (isEquivalence_chosenLeft E he' z)
    (H.toPseudofunctor.compOver
      (H.tensorSquare nf (H.toPseudofunctor.idOver (E.app z))) (sq' (E.app z)))
    (H.toPseudofunctor.compOver (sq (E.app z))
      (H.tensorSquare (H.toPseudofunctor.idOver (E.app z)) nf))
    (γ (E.obj z))

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The cell lies under the cell at a chosen object. -/
theorem overCell_pushCell (z : M') :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare nf (H.toPseudofunctor.idOver (E.app z))) (sq' (E.app z)))
      (H.toPseudofunctor.compOver (sq (E.app z))
        (H.tensorSquare (H.toPseudofunctor.idOver (E.app z)) nf))
      (pushCell E he' sq sq' nf γ z).hom (γ (E.obj z)).hom :=
  Pseudofunctor.overCell_under₂ (isEquivalence_chosenLeft E he' z) _ _ _

variable {sq sq'} {nA : FamilySquares MB.toTensorAssociator hA}
  {nA' : FamilySquares MB.toTensorAssociator hA'} {nD : FamilySquares MB'.toTensorAssociator hD}
  {nD' : FamilySquares MB'.toTensorAssociator hD'} (hn : SquaresNatural sq nA nD)
  (hn' : SquaresNatural sq' nA' nD') (hγ : CellNatural nA nA' γ)

include hn hn' hγ

/-- The cells under natural cells are natural. -/
theorem cellNatural_pushCell : CellNatural nD nD' (pushCell E he' sq sq' nf γ) :=
  fun {z z'} u => Pseudofunctor.OverCell.unique_under (isEquivalence_chosenLeft E he' z')
    (overCell_cellNatLeft nf (E.square u) hn (E.isEquivalence z)
      (overCell_pushCell E he' sq sq' nf γ z'))
    (overCell_cellNatRight nf (E.square u) hn' (E.isEquivalence z)
      (overCell_pushCell E he' sq sq' nf γ z))
    (hγ (E.liftMap u))

/-- The cells lie under the given ones at all equivalences. -/
theorem cellsOver_pushCell : CellsOver sq sq' nf γ (pushCell E he' sq sq' nf γ) := by
  intro z x i hi
  have hi' : Bicategory.IsEquivalence (H.tensorEnd i e') := isEquivalence_tensorEnd hi he'
  let n₁ := H.toPseudofunctor.compOver
    (H.tensorSquare nf (H.toPseudofunctor.idOver i)) (sq' i)
  let n₂ := H.toPseudofunctor.compOver (sq i) (H.tensorSquare (H.toPseudofunctor.idOver i) nf)
  let R := Pseudofunctor.under₂Iso hi' n₁ n₂ (γ x)
  have hR : H.toPseudofunctor.OverCell n₁ n₂ R.hom (γ x).hom :=
    Pseudofunctor.overCell_under₂ hi' _ _ _
  have e₁ := Pseudofunctor.OverCell.unique_under hi'
    (overCell_cellNatLeft nf (transitionSquare E i) hn (E.isEquivalence z) hR)
    (overCell_cellNatRight nf (transitionSquare E i) hn' (E.isEquivalence z)
      (overCell_pushCell E he' sq sq' nf γ z))
    (hγ (transition E i))
  have e₂ := (cancel_mono _).1
    (e₁.trans (cellNatural_pushCell E he' nf γ hn hn' hγ (𝟙 z)).symm)
  have e₃ : R.hom = (pushCell E he' sq sq' nf γ z).hom :=
    SymBicatGeneral.whiskerLeft_injective_of_isEquivalence
      (SymBicatGeneral.isEquivalence_tensorHom MB'.toTensorAssociator (isEquivalence_id P)
        (isEquivalence_id z)) _ _ e₂
  exact e₃ ▸ hR

/-- The cells under monoidal cells are monoidal. -/
theorem cellMonoidal_pushCell {RA : ∀ x y, MonoidalityCell MB.toTensorAssociator hA x y}
    {RA' : ∀ x y, MonoidalityCell MB.toTensorAssociator hA' x y}
    {RD : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD z w}
    {RD' : ∀ z w, MonoidalityCell MB'.toTensorAssociator hD' z w}
    (hR : SquaresMonoidal sq RA RD) (hR' : SquaresMonoidal sq' RA' RD')
    (hm : CellMonoidal RA RA' γ) : CellMonoidal RD RD' (pushCell E he' sq sq' nf γ) := fun z w =>
  Pseudofunctor.OverCell.unique_under
    (isEquivalence_monoidalityTargetEnd he' (E.isEquivalence z) (E.isEquivalence w))
    (overCell_cellMonoidalLeft (cellsOver_pushCell E he' nf γ hn hn' hγ) (E.isEquivalence z)
      (E.isEquivalence w) (hR' _ _ (E.isEquivalence z) (E.isEquivalence w)))
    (overCell_cellMonoidalRight (cellsOver_pushCell E he' nf γ hn hn' hγ) (E.isEquivalence z)
      (E.isEquivalence w) (hR _ _ (E.isEquivalence z) (E.isEquivalence w)))
    (hm _ _)

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] hn hn' hγ in
/-- Compatible cells lie over compatible cells. -/
theorem cellCompatible_of_under {g : P ⟶ P'} {q : X ⟶ X'} {ng : g ≫ e' ≅ e ≫ H.map q}
    {nf : f ≫ e' ≅ e ≫ H.map p} {γA : CellOver MB.toTensorAssociator hA hA' p}
    {δA : CellOver MB.toTensorAssociator hA hA' q}
    {γD : CellOver MB'.toTensorAssociator hD hD' f}
    {δD : CellOver MB'.toTensorAssociator hD hD' g}
    (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id M'))
    (he' : Bicategory.IsEquivalence e')
    (hγ : CellsOver sq sq' nf γA γD) (hδ : CellsOver sq sq' ng δA δD) {t : f ⟶ g} {s : p ⟶ q}
    (hts : H.toPseudofunctor.OverCell nf ng t s) (hc : CellCompatible γA δA s) :
    CellCompatible γD δD t := fun z =>
  Pseudofunctor.OverCell.unique_under (isEquivalence_chosenLeft E he' z)
    (((overCell_rightMap₂ hts _).whiskerRight _).comp (hδ _ (E.isEquivalence z)))
    ((hγ _ (E.isEquivalence z)).comp ((overCell_leftMap₂ hts _).whiskerLeft _))
    (hc _)

end HigherFusion

end
