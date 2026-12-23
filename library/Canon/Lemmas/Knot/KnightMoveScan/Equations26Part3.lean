/-
Equations of step 26 of the scan of the diagram with 38 crossings, part 3.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data12
import Canon.Lemmas.Knot.KnightMoveScan.Data13
import Canon.Lemmas.Knot.KnightMoveScan.Data14
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 26 of the scan of the diagram with 38 crossings, part 3

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 26
from number 670 on hold, 176 of them. -/
theorem chainOK_step26_from670 :
    (List.range' 670 176).all
      (step26.chainOK stage26 stage27 step26Keep) = true :=
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

/-- The boundaries of the pivots of step 26
from number 0 on hold, 426 of them. -/
theorem pivotOK_step26_from0 :
    (List.range' 0 426).all
      (step26.pivotOK stage26 step26Keep) = true :=
  all_range'_split 40 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 38 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
