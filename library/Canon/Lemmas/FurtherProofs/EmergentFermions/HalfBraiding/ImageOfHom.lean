/-
Half-braided objects with a 1-morphism to an image of a half-braided object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.AssociativityImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image

/-!
# Squares along 1-morphisms of half-braidings

Let `H` be a monoidal homomorphism and let the half-braiding of an object lie over one of the source
of `H`. Then a half-braiding with a 1-morphism to it lies over the same one, along a composite. In
particular a half-braided object that is equivalent to an image is an image.

## Main results

* `FurtherProofs.EmergentFermions.exists_squares_of_cells`
* `FurtherProofs.EmergentFermions.IsBraidedImage.of_hom`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

namespace FurtherProofs.EmergentFermions

section Cells

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {a : B} {z w : D} {X : BraidingCells S a}
  {Y : BraidingCells S' w} {Z : BraidingCells S' z} {e : w ⟶ H.obj a}
  {sq : BraidSquares H e X.app Y.app}

/-- **Squares along a 1-morphism of half-braidings.** -/
theorem exists_squares_of_cells (hn : SquaresNatural sq X.squares Y.squares)
    (hm : SquaresMonoidal sq X.monoidality Y.monoidality) {f : z ⟶ w}
    {γ : CellOver S' Z.app Y.app f} (hγ : CellNatural Z.squares Y.squares γ)
    (hγ' : CellMonoidal Z.monoidality Y.monoidality γ) :
    ∃ sq' : BraidSquares H (f ≫ e) X.app Z.app, SquaresNatural sq' X.squares Z.squares ∧
      SquaresMonoidal sq' X.monoidality Z.monoidality := by
  let nf : f ≫ e ≅ (f ≫ e) ≫ H.map (𝟙 a) :=
    (ρ_ (f ≫ e)).symm ≪≫ whiskerLeftIso (f ≫ e) (H.mapId a).symm
  have hid (x : B) := SymBicatGeneral.isEquivalence_tensorHom S (.id x) (.id a)
  have hsq {z : D} {x : B} (i : z ⟶ H.obj x) := exists_overCell_compOver_first (hid x)
    (H.tensorSquare (H.toPseudofunctor.idOver i) nf)
    (H.toPseudofunctor.compOver (H.tensorSquare nf (H.toPseudofunctor.idOver i)) (sq i))
    (γ z).symm (idCell X.app x).symm
  choose sq' hsq' using @hsq
  refine ⟨@sq', ?_, ?_⟩
  · intro z z' x x' i i' hi u g n
    have h := overCell_cellNatRight nf n hn hi (hsq' i).inv
    rw [← hγ u, ← cellNatural_idCell X.squares g] at h
    have h₁ := ((hsq' i').whiskerLeft (H.tensorSquare (H.toPseudofunctor.idOver (f ≫ e)) n)).comp h
    simp only [Iso.symm_hom, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp] at h₁
    exact overCell_fst_of_pasteNat (hid x') (overCell_tensorInterchange n nf) h₁
  · intro z w x y i j hi hj
    have hγ : CellsOver @sq' sq nf (idCell X.app) γ := fun _ _ i _ => (hsq' i).inv
    have h := overCell_cellMonoidalLeft hγ hi hj (hm i j hi hj)
    rw [hγ' z w, cellMonoidal_idCell X.monoidality x y] at h
    have h₁ := (Pseudofunctor.OverCell.pasteNat (overCell_assocNat nf _ _) <|
      Pseudofunctor.OverCell.pasteNat (hγ.cellAtTensor (isEquivalence_tensorEnd hi hj))
        (overCell_assocNat _ _ nf)).inv.comp h
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h₁
    exact .of_whiskerRight (SymBicatGeneral.isEquivalence_tensorHom S (.id x) (hid y)) h₁

end Cells

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

/-- **A half-braided object equivalent to an image is an image.** -/
theorem IsBraidedImage.of_hom {X : HalfBraided MB} {Y Y' : HalfBraided MB'} (f : Y' ⟶ Y)
    (hf : Bicategory.IsEquivalence (TwoHalfBraiding.Hom.hom f)) (h : IsBraidedImage H X Y) :
    IsBraidedImage H X Y' := by
  obtain ⟨e, sq, he, hn, hm⟩ := h
  obtain ⟨sq', h⟩ := exists_squares_of_cells (Z := Y'.braiding.cells) hn hm f.natural f.monoidal
  exact ⟨f.hom ≫ e, sq', hf.comp he, h⟩

end FurtherProofs.EmergentFermions
