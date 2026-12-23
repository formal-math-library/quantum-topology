/-
Equations of step 27 of the scan of the diagram with 38 crossings, part 5.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data14
import Canon.Lemmas.Knot.KnightMoveScan.Data15
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 27 of the scan of the diagram with 38 crossings, part 5

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The boundaries of the pivots of step 27
from number 350 on hold, 548 of them. -/
theorem pivotOK_step27_from350 :
    (List.range' 350 548).all
      (step27.pivotOK stage27 step27Keep) = true :=
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
