/-
Equations of step 32 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations32Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations32Part2
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 32 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 32 hold. -/
theorem chainOK_step32 :
    (List.range stage33.size).all
      (step32.chainOK stage32 stage33 step32Keep) = true :=
  all_range_of_range' <|
  all_range'_split 276 (by decide +kernel) chainOK_step32_from0 <|
  chainOK_step32_from276

/-- The boundaries of the pivots of step 32 hold. -/
theorem pivotOK_step32 :
    (List.range step32.numPivots).all
      (step32.pivotOK stage32 step32Keep) = true :=
  all_range_of_range' <|
  pivotOK_step32_from0

end KnightMoveScan

end Knot
