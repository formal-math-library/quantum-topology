/-
Equations of step 23 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data7
import Canon.Lemmas.Knot.KnightMoveScan.Data8
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 23 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 23 hold. -/
theorem chainOK_step23 :
    (List.range stage24.size).all (step23.chainOK stage23 stage24 step23Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 19 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 36 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 17 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 23 hold. -/
theorem pivotOK_step23 :
    (List.range step23.numPivots).all (step23.pivotOK stage23 step23Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 103 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 88 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 78 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

end KnightMoveScan

end Knot
