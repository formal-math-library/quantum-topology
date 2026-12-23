/-
Equations of step 29 of the scan of the diagram with 38 crossings, part 2.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data16
import Canon.Lemmas.Knot.KnightMoveScan.Data17
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 29 of the scan of the diagram with 38 crossings, part 2

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 29
from number 266 on hold, 146 of them. -/
theorem chainOK_step29_from266 :
    (List.range' 266 146).all
      (step29.chainOK stage29 stage30 step29Keep) = true :=
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

/-- The boundaries of the pivots of step 29
from number 0 on hold, 288 of them. -/
theorem pivotOK_step29_from0 :
    (List.range' 0 288).all
      (step29.pivotOK stage29 step29Keep) = true :=
  all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
