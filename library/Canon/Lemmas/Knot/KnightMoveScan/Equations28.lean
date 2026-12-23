/-
Equations of step 28 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations28Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations28Part2
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 28 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 28 hold. -/
theorem chainOK_step28 :
    (List.range stage29.size).all
      (step28.chainOK stage28 stage29 step28Keep) = true :=
  all_range_of_range' <|
  all_range'_split 261 (by decide +kernel) chainOK_step28_from0 <|
  chainOK_step28_from261

/-- The boundaries of the pivots of step 28 hold. -/
theorem pivotOK_step28 :
    (List.range step28.numPivots).all
      (step28.pivotOK stage28 step28Keep) = true :=
  all_range_of_range' <|
  pivotOK_step28_from0

end KnightMoveScan

end Knot
