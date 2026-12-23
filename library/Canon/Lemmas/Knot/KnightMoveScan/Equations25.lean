/-
Equations of step 25 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations25Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations25Part2
import Canon.Lemmas.Knot.KnightMoveScan.Equations25Part3
import Canon.Lemmas.Knot.KnightMoveScan.Equations25Part4
import Canon.Lemmas.Knot.KnightMoveScan.Equations25Part5
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 25 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 25 hold. -/
theorem chainOK_step25 :
    (List.range stage26.size).all
      (step25.chainOK stage25 stage26 step25Keep) = true :=
  all_range_of_range' <|
  all_range'_split 187 (by decide +kernel) chainOK_step25_from0 <|
  all_range'_split 222 (by decide +kernel) chainOK_step25_from187 <|
  all_range'_split 166 (by decide +kernel) chainOK_step25_from409 <|
  all_range'_split 151 (by decide +kernel) chainOK_step25_from575 <|
  chainOK_step25_from726

/-- The boundaries of the pivots of step 25 hold. -/
theorem pivotOK_step25 :
    (List.range step25.numPivots).all
      (step25.pivotOK stage25 step25Keep) = true :=
  all_range_of_range' <|
  pivotOK_step25_from0

end KnightMoveScan

end Knot
