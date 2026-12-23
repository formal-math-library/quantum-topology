/-
Cells over left unitors along monoidal equivalences, at arbitrary ends.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LawsTransfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Monoidal

/-!
# Left unitors of images of half-braidings

Let `H` be a monoidal equivalence and `U` a unit of the centre of its target. The cells of `U` over
left unitors lie over those of the unit pulled back along `H`, at every image of a half-braiding.

* `FurtherProofs.EmergentFermions.cellsOver_leftOver_of_squares`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- The cells over left unitors lie over one another, at every image of a half-braiding. -/
theorem cellsOver_leftOver_of_squares
    (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id B')) (hH : H.HTA1 MB MB')
    (hH' : H.HTA2 MB MB') (U : CentreUnit MB') {P : B'} {a : B} {i : P ⟶ H.obj a}
    (hi : Bicategory.IsEquivalence i) {g : TwoHalfBraiding MB a} {g' : TwoHalfBraiding MB' P}
    {sq : BraidSquares H i g.app g'.app} (hn : SquaresNatural sq g.squares g'.squares)
    (hm : SquaresMonoidal sq g.monoidality g'.monoidality) :
    CellsOver (tensorBraidSquares (unitSquares H U) sq) sq (γSquareAt i) (leftOver E hH U g)
      (U.left g') := by
  have ha := isEquivalence_id (H.obj a)
  have hι := isEquivalence_ι H
  have ht := isEquivalence_tensorEnd hι hi
  have hp := squaresNatural_push E ha g
  let o : TwoHalfBraiding.Hom g g := 𝟙 (⟨a, g⟩ : HalfBraided MB)
  let n : i ≫ 𝟙 (H.obj a) ≅ i ≫ H.map (𝟙 a) := whiskerLeftIso i (H.mapId a).symm
  let j : TwoHalfBraiding.Hom g' (imageBraiding E hH g) :=
    ⟨i, pushCell E ha sq (imageSquare E hH g) n (idCell _),
      cellNatural_pushCell E ha n _ hn hp o.natural,
      cellMonoidal_pushCell E ha n _ hn hp o.natural hm (squaresMonoidal_push E ha g) o.monoidal⟩
  have hj : CellsOver sq (imageSquare E hH g) n (idCell _) j.cell :=
    cellsOver_pushCell E ha n _ hn hp o.natural
  let γ := leftOver E hH U g
  let γ' := pullCell ht (tensorBraidSquares (unitSquares H U) sq) sq (γSquareAt i) (U.left g')
  have hγ : CellsOver (tensorBraidSquares (unitSquares H U) sq) sq (γSquareAt i) γ' (U.left g') :=
    cellsOver_pullCell ht _ _
      (SquaresNatural.tensor hι hi (squaresNatural_pull hι U.braiding) hn) hn (U.left_natural g')
  have h₁ := cellCompatible_of_over ht
    (((cellsOver_idCell (unitSquares H U)).tensor hι hi hj).compCell (cellsOver_leftOver E hH U g))
    (hγ.compCell hj) (overCell_lNat n) (U.left_square j)
  have h₂ := (pullCentreUnit E hH U hH').left_square o
  let t := MB.tensorUnit.lNat (𝟙 a) ≪≫ ρ_ _
  have e : γ = γ' := funext fun x => by
    have : IsIso (rightMap₂ (S := MB.toTensorAssociator) t.hom x) :=
      ((tensorRightBy _ x).map₂Iso t).isIso_hom
    exact Iso.ext ((cancel_epi (rightMap₂ t.hom x ▷ g.app x)).1
      ((h₂.comp (cellCompatible_rightUnitor γ) x).trans
        (h₁.comp (cellCompatible_rightUnitor γ') x).symm))
  exact (congrArg (CellsOver _ sq (γSquareAt i) · (U.left g')) e).mpr hγ

end FurtherProofs.EmergentFermions
