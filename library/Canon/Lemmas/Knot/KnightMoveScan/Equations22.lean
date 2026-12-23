/-
Equations of step 22 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data6
import Canon.Lemmas.Knot.KnightMoveScan.Data7
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 22 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 22 hold. -/
theorem chainOK_step22 :
    (List.range stage23.size).all (step22.chainOK stage22 stage23 step22Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 21 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 28 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 23 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 20 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 33 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 22 hold. -/
theorem pivotOK_step22 :
    (List.range step22.numPivots).all (step22.pivotOK stage22 step22Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 99 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 84 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 70 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

end KnightMoveScan

end Knot
