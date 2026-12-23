import Canon.Lemmas.FurtherTheory.RibbonTurns.DiagonalRotations

/-!
# The half turn

The half turn about the axis of composition negates the coordinates of the two delooping
directions.  So a diagram on all pictures identifies its values on cells with those that reverse the
two directions: the feature of the action of `O(3)` on categories with adjoints in Lurie's
Remark 4.4.10 (i), for this rotation.

## Main definitions and results

* `FurtherTheory.RibbonTurns.flipDirections`: the reversal of the two delooping directions.
* `FurtherTheory.RibbonTurns.halfTurnIso`: the natural isomorphism of pictures.
-/

open CategoryTheory HigherFusion

noncomputable section

namespace FurtherTheory.RibbonTurns

/-- The signs of the half turn about the last axis. -/
def halfTurnSigns : diagonalSigns :=
  ⟨![-1, -1, 1], show (-1 : ℤˣ) * -1 * 1 = 1 by decide⟩

/-- The half turn about the last axis, as a rotation. -/
def halfTurn : Matrix.rotationGroup 3 :=
  diagonalRotation halfTurnSigns

/-- Reversing the two delooping directions, on cells and their operators. -/
def flipDirections : BoxCell ⥤ BoxCell :=
  flip halfTurnSigns

/-- **The half turn reverses the delooping directions.**  In the category of pictures the cells are
naturally isomorphic to those with these two directions reversed. -/
def halfTurnIso : flipDirections ⋙ BoxCell.toPicture ≅ BoxCell.toPicture :=
  flipPictureIso halfTurnSigns

end FurtherTheory.RibbonTurns

end
