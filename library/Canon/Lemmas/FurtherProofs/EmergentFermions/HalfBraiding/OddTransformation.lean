/-
Images of odd pairs along equivalent monoidal homomorphisms.
-/
import Canon.Lemmas.Bicategory.TransformedMates
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageTransformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.OddPair

/-!
# Images of odd pairs along equivalent homomorphisms

The images of an odd pair along two monoidal homomorphisms that are equivalent with their tensor
products are the same.

## Main results

* `FurtherProofs.EmergentFermions.SquaresAlong.tensor`: the squares of tensor products.
* `FurtherProofs.EmergentFermions.SquaresAlong.cellsOver`: cells over 1-morphisms.
* `FurtherProofs.EmergentFermions.OddCells.IsImage.of_areTensorEquivalent`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H H' : MonoidalHomomorphismData U U'}

section

variable {θ : MonoidalTransformationData H H'} {P Q : M'} {X Y : M}
  {e : P ⟶ H.obj X} {e' : P ⟶ H'.obj X} {hA : BraidFamily S X} {hD : BraidFamily S' P}
  {d : Q ⟶ H.obj Y} {d' : Q ⟶ H'.obj Y} {kA : BraidFamily S Y} {kD : BraidFamily S' Q}
  {c₀ : e ≫ θ.app X ≅ e'} {d₀ : d ≫ θ.app Y ≅ d'} {sq : BraidSquares H e hA hD}
  {sq' : BraidSquares H' e' hA hD} {sk : BraidSquares H d kA kD} {sk' : BraidSquares H' d' kA kD}

/-- The squares of tensor products correspond to one another along a transformation. -/
theorem SquaresAlong.tensor (hω : θ.AssocCube) (h : SquaresAlong θ c₀ sq sq')
    (hk : SquaresAlong θ d₀ sk sk') :
    SquaresAlong θ (θ.tensorEndIso c₀ d₀) (tensorBraidSquares sq sk)
      (tensorBraidSquares sq' sk') := fun _ _ _ _ c hi =>
  θ.compOver_squareComm (θ.ωSquareAt_squareComm hω c₀ d₀ c) <|
  θ.compOver_squareComm (θ.tensorSquare_squareComm (θ.idOver_squareComm c₀) (hk c hi)) <|
  θ.compOver_squareComm (θ.ωInvSquareAt_squareComm hω c₀ c d₀) <|
  θ.compOver_squareComm (θ.tensorSquare_squareComm (h c hi) (θ.idOver_squareComm d₀)) <|
  θ.ωSquareAt_squareComm hω c c₀ d₀

/-- Cells that lie over cells along a homomorphism do so along an equivalent one. -/
theorem SquaresAlong.cellsOver (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))
    (h : SquaresAlong θ c₀ sq sq') (hk : SquaresAlong θ d₀ sk sk') {f : P ⟶ Q} {p : X ⟶ Y}
    {nf : f ≫ d ≅ e ≫ H.map p} {nf' : f ≫ d' ≅ e' ≫ H'.map p}
    (hn : SquareComm (pasteNat nf (θ.naturality p)) nf' c₀.hom d₀.hom) {γA : CellOver S hA kA p}
    {γD : CellOver S' hD kD f} (hγ : CellsOver sq sk nf γA γD) : CellsOver sq' sk' nf' γA γD := by
  intro z x i hi
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hθ x
  let c : (i ≫ r) ≫ θ.app x ≅ i := α_ _ _ _ ≪≫ whiskerLeftIso i ε ≪≫ ρ_ i
  have hir : Bicategory.IsEquivalence (i ≫ r) := hi.comp ⟨θ.app x, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  exact θ.overCell_map
    (θ.compOver_squareComm (θ.tensorSquare_squareComm hn (θ.idOver_squareComm c)) (hk c hir))
    (θ.compOver_squareComm (h c hir) (θ.tensorSquare_squareComm (θ.idOver_squareComm c) hn))
    (hγ (i ≫ r) hir)

end

/-- **Images of odd pairs along equivalent homomorphisms.** -/
theorem OddCells.IsImage.of_areTensorEquivalent {X : OddCells S} {Z : OddCells S'}
    (h : X.IsImage H Z) (hH : AreTensorEquivalent H H') : X.IsImage H' Z := by
  obtain ⟨E, E', na, nm, nl, ha, hm, hl⟩ := h
  obtain ⟨θ, hθ, hω⟩ := hH
  have hω := θ.mbta1_iff_assocCube.1 hω
  obtain ⟨sq, hs, h₁, h₂⟩ := exists_squaresAlong hθ hω E.natural E.monoidal
  obtain ⟨sq', hs', h₁', h₂'⟩ := exists_squaresAlong hθ hω E'.natural E'.monoidal
  exact ⟨⟨_, E.isEquivalence.comp (hθ _), sq, h₁, h₂⟩,
    ⟨_, E'.isEquivalence.comp (hθ _), sq', h₁', h₂'⟩, _, _, _,
    (hs.tensor hω hs').cellsOver hθ hs' (conjSquare_squareComm _ _ _) ha,
    (hs'.tensor hω hs').cellsOver hθ hs (conjSquare_squareComm _ _ _) hm,
    hs'.cellsOver hθ hs' (conjSquare_squareComm _ _ _) hl⟩

end FurtherProofs.EmergentFermions
