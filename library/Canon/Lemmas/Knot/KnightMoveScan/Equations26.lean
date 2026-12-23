/-
Equations of step 26 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations26Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations26Part2
import Canon.Lemmas.Knot.KnightMoveScan.Equations26Part3
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 26 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 26 hold. -/
theorem chainOK_step26 :
    (List.range stage27.size).all
      (step26.chainOK stage26 stage27 step26Keep) = true :=
  all_range_of_range' <|
  all_range'_split 326 (by decide +kernel) chainOK_step26_from0 <|
  all_range'_split 344 (by decide +kernel) chainOK_step26_from326 <|
  chainOK_step26_from670

/-- The boundaries of the pivots of step 26 hold. -/
theorem pivotOK_step26 :
    (List.range step26.numPivots).all
      (step26.pivotOK stage26 step26Keep) = true :=
  all_range_of_range' <|
  pivotOK_step26_from0

end KnightMoveScan

end Knot
