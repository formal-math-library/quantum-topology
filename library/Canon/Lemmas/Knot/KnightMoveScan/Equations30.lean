/-
Equations of step 30 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations30Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations30Part2
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 30 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 30 hold. -/
theorem chainOK_step30 :
    (List.range stage31.size).all
      (step30.chainOK stage30 stage31 step30Keep) = true :=
  all_range_of_range' <|
  all_range'_split 251 (by decide +kernel) chainOK_step30_from0 <|
  chainOK_step30_from251

/-- The boundaries of the pivots of step 30 hold. -/
theorem pivotOK_step30 :
    (List.range step30.numPivots).all
      (step30.pivotOK stage30 step30Keep) = true :=
  all_range_of_range' <|
  pivotOK_step30_from0

end KnightMoveScan

end Knot
