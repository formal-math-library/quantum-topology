/-
Equations of step 27 of the scan of the diagram with 38 crossings, part 3.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data14
import Canon.Lemmas.Knot.KnightMoveScan.Data15
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 27 of the scan of the diagram with 38 crossings, part 3

Part of the equations of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 27
from number 278 on hold, 101 of them. -/
theorem chainOK_step27_from278 :
    (List.range' 278 101).all
      (step27.chainOK stage27 stage28 step27Keep) = true :=
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 1 (by decide +kernel) (by decide +kernel) <|
  all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
  by decide +kernel

end KnightMoveScan

end Knot
