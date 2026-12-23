/-
Equations of step 24 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data8
import Canon.Lemmas.Knot.KnightMoveScan.Data9
import Canon.Lemmas.Knot.KnightMoveScan.Data10
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 24 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 24 hold. -/
theorem chainOK_step24 :
    (List.range stage25.size).all (step24.chainOK stage24 stage25 step24Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 3 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 16 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 14 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 12 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 4 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 7 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 10 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 6 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 8 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 11 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 15 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 13 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 5 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 9 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 24 hold. -/
theorem pivotOK_step24 :
    (List.range step24.numPivots).all (step24.pivotOK stage24 step24Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 47 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 43 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 39 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

end KnightMoveScan

end Knot
