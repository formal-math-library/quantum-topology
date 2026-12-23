/-
The marks of half-braided objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SingleCells

/-!
# The marks of half-braided objects

Let `s` be an endomorphism of the unit. A half-braiding of `x` has a square at `s`, and the cells
over `s` at `x` that are inverse to this square are its marks.

## Main definition

* `FurtherProofs.EmergentFermions.IsMarkOf`: the marks of a half-braiding.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}

/-- The cell `κ` over `s` at `x` is inverse to the square of a half-braiding of `x` at `s`. -/
def IsMarkOf {x : D} {h : BraidFamily MD.toTensorAssociator x}
    (n : FamilySquares MD.toTensorAssociator h)
    (κ : CellAt U.braiding.app U.braiding.app s x) : Prop :=
  ∃ e : h MD.tensorUnit.unit ≫ U.braiding.app x ≅ 𝟙 _,
    SquareComm (pasteNat (n s) κ) (idNat (MD.tensorHom (𝟙 x) s)) e.hom e.hom

end FurtherProofs.EmergentFermions
