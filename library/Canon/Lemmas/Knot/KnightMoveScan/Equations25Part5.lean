/-
Equations of step 25 of the scan of the diagram with 38 crossings, part 5.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data10
import Canon.Lemmas.Knot.KnightMoveScan.Data11
import Canon.Lemmas.Knot.KnightMoveScan.Data12
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 25 of the scan of the diagram with 38 crossings, part 5

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 25
from number 726 on hold, 8 of them. -/
theorem chainOK_step25_from726 :
    (List.range' 726 8).all
      (step25.chainOK stage25 stage26 step25Keep) = true :=
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

/-- The boundaries of the pivots of step 25
from number 0 on hold, 934 of them. -/
theorem pivotOK_step25_from0 :
    (List.range' 0 934).all
      (step25.pivotOK stage25 step25Keep) = true :=
  all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
