/-
Equations of step 27 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Knot.KnightMoveScan.Equations27Part1
import Canon.Lemmas.Knot.KnightMoveScan.Equations27Part2
import Canon.Lemmas.Knot.KnightMoveScan.Equations27Part3
import Canon.Lemmas.Knot.KnightMoveScan.Equations27Part4
import Canon.Lemmas.Knot.KnightMoveScan.Equations27Part5
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 27 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 27 hold. -/
theorem chainOK_step27 :
    (List.range stage28.size).all
      (step27.chainOK stage27 stage28 step27Keep) = true :=
  all_range_of_range' <|
  all_range'_split 157 (by decide +kernel) chainOK_step27_from0 <|
  all_range'_split 121 (by decide +kernel) chainOK_step27_from157 <|
  all_range'_split 101 (by decide +kernel) chainOK_step27_from278 <|
  chainOK_step27_from379

/-- The boundaries of the pivots of step 27 hold. -/
theorem pivotOK_step27 :
    (List.range step27.numPivots).all
      (step27.pivotOK stage27 step27Keep) = true :=
  all_range_of_range' <|
  all_range'_split 350 (by decide +kernel) pivotOK_step27_from0 <|
  pivotOK_step27_from350

end KnightMoveScan

end Knot
