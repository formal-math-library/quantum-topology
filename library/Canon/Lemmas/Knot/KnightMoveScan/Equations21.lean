/-
Equations of step 21 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data6
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 21 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 21 hold. -/
theorem chainOK_step21 :
    (List.range stage22.size).all (step21.chainOK stage21 stage22 step21Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 21 hold. -/
theorem pivotOK_step21 :
    (List.range step21.numPivots).all (step21.pivotOK stage21 step21Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 107 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 87 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 76 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

end KnightMoveScan

end Knot
