/-
The half-braiding of the unit, pulled back along a monoidal homomorphism, absorbs itself.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LawsTransfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair

/-!
# The half-braiding of the unit pulled back

The half-braiding of the unit of the centre is absorbed by every half-braiding, so by itself. This
remains so after pulling back along a monoidal homomorphism that is an equivalence on every category
of 1-cells (`FurtherProofs.EmergentFermions.exists_unitCell_pull`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {MB : MonoidalBicategory B} {MD : MonoidalBicategory D}

/-- The half-braiding of the unit, pulled back along a monoidal homomorphism, absorbs itself. -/
theorem exists_unitCell_pull (H : MonoidalHomomorphism MB MD)
    [∀ a b, (H.mapFunctor a b).IsEquivalence] (U : CentreUnit MD)
    {f : MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    (i : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ f) :
    ∃ (X : TwoHalfBraiding MB MB.tensorUnit.unit)
      (E : X.cells.ImageData H.toMonoidalHomomorphismData U.braiding.cells)
      (n : MD.tensorUnit.lApp MD.tensorUnit.unit ≫ E.hom ≅
        H.toMonoidalHomomorphismData.tensorEnd E.hom E.hom ≫ H.map f)
      (γ : CellOver MB.toTensorAssociator (tensorFamily X.app X.app) X.app f),
      CellNatural (tensorFamilySquares X.squares X.squares) X.squares γ ∧
      CellMonoidal (tensorMonoidality MB.pentagonator X.monoidality X.monoidality)
        X.monoidality γ ∧
      CellsOver (tensorBraidSquares E.squares E.squares) E.squares n γ (U.left U.braiding) := by
  let G := H.toMonoidalHomomorphismData
  have (a b : B) : (G.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    inferInstanceAs (H.mapFunctor a b).IsEquivalence
  have hG : G.HTA1 MB MD := H.hta1
  have hι := isEquivalence_ι G
  have hn := squaresNatural_pull hι U.braiding
  have hm := squaresMonoidal_pull hι U.braiding
  have hn₂ := hn.tensor hι hι hn
  let n := γSquareAt G.ι.hom ≪≫ whiskerLeftIso _ (G.map₂Iso i)
  exact ⟨pullHalfBraiding hι U.braiding hG, ⟨G.ι.hom, hι, pullSquare hι U.braiding, hn, hm⟩, n,
    pullCell (isEquivalence_tensorEnd hι hι) (tensorBraidSquares _ _) _ n
      (U.left U.braiding), cellNatural_pullCell _ _ _ hn₂ hn (U.left_natural _),
    cellMonoidal_pullCell _ _ _ hn₂ hn (U.left_natural _) (hm.tensor hG hι hι hm) hm
      (U.left_monoidal _), cellsOver_pullCell _ _ _ hn₂ hn (U.left_natural _)⟩

end FurtherProofs.EmergentFermions
