/-
Equations of step 29 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations29Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations29Part2
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 29 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 29 hold. -/
theorem chainOK_step29 :
    (List.range stage30.size).all
      (step29.chainOK stage29 stage30 step29Keep) = true :=
  all_range_of_range' <|
  all_range'_split 266 (by decide +kernel) chainOK_step29_from0 <|
  chainOK_step29_from266

/-- The boundaries of the pivots of step 29 hold. -/
theorem pivotOK_step29 :
    (List.range step29.numPivots).all
      (step29.pivotOK stage29 step29Keep) = true :=
  all_range_of_range' <|
  pivotOK_step29_from0

end KnightMoveScan

end Knot
