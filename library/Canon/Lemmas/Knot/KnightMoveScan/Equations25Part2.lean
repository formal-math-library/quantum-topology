/-
Equations of step 25 of the scan of the diagram with 38 crossings, part 2.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data10
import Canon.Lemmas.Knot.KnightMoveScan.Data11
import Canon.Lemmas.Knot.KnightMoveScan.Data12
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 25 of the scan of the diagram with 38 crossings, part 2

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 25
from number 187 on hold, 222 of them. -/
theorem chainOK_step25_from187 :
    (List.range' 187 222).all
      (step25.chainOK stage25 stage26 step25Keep) = true :=
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
