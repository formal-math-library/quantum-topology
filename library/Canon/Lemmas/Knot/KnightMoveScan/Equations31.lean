/-
Equations of step 31 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data18
import Canon.Lemmas.Knot.KnightMoveScan.Data19
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 31 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 31 hold. -/
theorem chainOK_step31 :
    (List.range stage32.size).all (step31.chainOK stage31 stage32 step31Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 31 hold. -/
theorem pivotOK_step31 :
    (List.range step31.numPivots).all (step31.pivotOK stage31 step31Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 37 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

end KnightMoveScan

end Knot
