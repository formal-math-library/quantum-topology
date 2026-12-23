/-
Equations of step 30 of the scan of the diagram with 38 crossings, part 2.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data17
import Canon.Lemmas.Knot.KnightMoveScan.Data18
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 30 of the scan of the diagram with 38 crossings, part 2

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 30
from number 251 on hold, 143 of them. -/
theorem chainOK_step30_from251 :
    (List.range' 251 143).all
      (step30.chainOK stage30 stage31 step30Keep) = true :=
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

/-- The boundaries of the pivots of step 30
from number 0 on hold, 301 of them. -/
theorem pivotOK_step30_from0 :
    (List.range' 0 301).all
      (step30.pivotOK stage30 step30Keep) = true :=
  all_range'_split 40 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 38 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 18 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
