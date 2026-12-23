/-
The gradings of the model categories `TwoColour` and `ShiftedLattice P`.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Canon.Lemmas.GradedCategory.ShiftedLattice
import Canon.Lemmas.GradedCategory.TwoColour

/-!
# Two graded preadditive model categories

* `TwoColour`, the category of pairs of integer matrices: the first matrix of a morphism has
  degree `0`, the second has degree the difference of the shifts of the objects.
* `ShiftedLattice P`, the category of free abelian groups of finite rank with a degree label:
  every morphism has degree the difference of the labels.
-/

open CategoryTheory

/-- The grading of the hom groups of `TwoColour` by `TwoColour.deg`. -/
instance TwoColour.gradedPreadditive : GradedPreadditive TwoColour where
  homDeg := TwoColour.deg
  isInternal := TwoColour.isInternal_deg
  id_mem := TwoColour.id_mem_deg
  comp_mem := TwoColour.comp_mem_deg

/-- The grading of the hom groups of `ShiftedLattice P` by `ShiftedLattice.deg`. -/
instance ShiftedLattice.gradedPreadditive (P : Prop) : GradedPreadditive (ShiftedLattice P) where
  homDeg := ShiftedLattice.deg
  isInternal := ShiftedLattice.isInternal_deg
  id_mem := ShiftedLattice.id_mem_deg
  comp_mem := ShiftedLattice.comp_mem_deg
