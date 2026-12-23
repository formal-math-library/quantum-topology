/-
Equations of step 27 of the scan of the diagram with 38 crossings, part 4.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data14
import Canon.Lemmas.Knot.KnightMoveScan.Data15
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 27 of the scan of the diagram with 38 crossings, part 4

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 27
from number 379 on hold, 55 of them. -/
theorem chainOK_step27_from379 :
    (List.range' 379 55).all
      (step27.chainOK stage27 stage28 step27Keep) = true :=
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

/-- The boundaries of the pivots of step 27
from number 0 on hold, 350 of them. -/
theorem pivotOK_step27_from0 :
    (List.range' 0 350).all
      (step27.pivotOK stage27 step27Keep) = true :=
  all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
