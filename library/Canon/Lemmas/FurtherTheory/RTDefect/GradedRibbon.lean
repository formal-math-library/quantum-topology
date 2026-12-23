/-
Two ribbon categories of lines graded by a group of order three.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.GradedAlgebra
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.TensorCat.LinearRibbonCat

/-!
# Ribbon categories of graded lines

Over the field with seven elements the lines graded by `ℤ/3` with the braiding `2 ^ (x y)` form a
ribbon category with the twists `1, 2, 2`, and so do their finite direct sums, which contain the
group algebra.

* `FurtherTheory.RTDefect.lineRibbon`: the lines.
* `FurtherTheory.RTDefect.gradedRibbon`: their direct sums.
* `FurtherTheory.RTDefect.groupAlgebra`: the sum of all lines as an algebra.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed
open DefectTQFT.RTDefect.GradedAlgebra

noncomputable section

namespace FurtherTheory.RTDefect

/-- The lines graded by `ℤ/3`. -/
abbrev lineRibbon : LinearRibbonCat.{0, 0} (ZMod 7) where
  Obj := Pointed bicharThree
  twist := twistThree
  isRibbon := isRibbon_quadraticTwist bicharThree

/-- The direct sums of lines graded by `ℤ/3`. -/
abbrev gradedRibbon : LinearRibbonCat.{1, 0} (ZMod 7) where
  Obj := Graded
  twist := VecG.twist CyclicLift.cocycle
  isRibbon := VecG.isRibbon_twist CyclicLift.cocycle

/-- The sum of all lines with the multiplication of degrees. -/
abbrev groupAlgebra : Mon gradedRibbon.Obj where
  X := all
  mon := frobenius.toMonObj

end FurtherTheory.RTDefect

end
