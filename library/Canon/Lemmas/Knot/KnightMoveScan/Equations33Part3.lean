/-
Equations of step 33 of the scan of the diagram with 38 crossings, part 3.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data20
import Canon.Lemmas.Knot.KnightMoveScan.Data21
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 33 of the scan of the diagram with 38 crossings, part 3

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 33
from number 299 on hold, 75 of them. -/
theorem chainOK_step33_from299 :
    (List.range' 299 75).all
      (step33.chainOK stage33 stage34 step33Keep) = true :=
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

/-- The boundaries of the pivots of step 33
from number 0 on hold, 512 of them. -/
theorem pivotOK_step33_from0 :
    (List.range' 0 512).all
      (step33.pivotOK stage33 step33Keep) = true :=
  all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
