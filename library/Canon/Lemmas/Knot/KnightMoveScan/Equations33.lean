/-
Equations of step 33 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations33Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations33Part2
import Canon.Lemmas.Knot.KnightMoveScan.Equations33Part3
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 33 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 33 hold. -/
theorem chainOK_step33 :
    (List.range stage34.size).all
      (step33.chainOK stage33 stage34 step33Keep) = true :=
  all_range_of_range' <|
  all_range'_split 147 (by decide +kernel) chainOK_step33_from0 <|
  all_range'_split 152 (by decide +kernel) chainOK_step33_from147 <|
  chainOK_step33_from299

/-- The boundaries of the pivots of step 33 hold. -/
theorem pivotOK_step33 :
    (List.range step33.numPivots).all
      (step33.pivotOK stage33 step33Keep) = true :=
  all_range_of_range' <|
  pivotOK_step33_from0

end KnightMoveScan

end Knot
