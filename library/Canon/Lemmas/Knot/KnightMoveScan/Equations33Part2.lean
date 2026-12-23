/-
Equations of step 33 of the scan of the diagram with 38 crossings, part 2.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data20
import Canon.Lemmas.Knot.KnightMoveScan.Data21
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 33 of the scan of the diagram with 38 crossings, part 2

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 33
from number 147 on hold, 152 of them. -/
theorem chainOK_step33_from147 :
    (List.range' 147 152).all
      (step33.chainOK stage33 stage34 step33Keep) = true :=
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
