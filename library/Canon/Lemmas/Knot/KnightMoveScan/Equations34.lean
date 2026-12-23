/-
Equations of step 34 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data21
import Canon.Lemmas.Knot.KnightMoveScan.Data22
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 34 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 34 hold. -/
theorem chainOK_step34 :
    (List.range stage35.size).all (step34.chainOK stage34 stage35 step34Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 2 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 34 hold. -/
theorem pivotOK_step34 :
    (List.range step34.numPivots).all (step34.pivotOK stage34 step34Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 35 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

end KnightMoveScan

end Knot
