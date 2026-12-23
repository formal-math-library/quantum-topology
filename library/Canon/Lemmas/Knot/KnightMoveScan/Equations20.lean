/-
Equations of step 20 of the scan of the diagram with 38 crossings.
-/
import Canon.Lemmas.Khovanov.ColourScan.Sound
import Canon.Lemmas.Knot.KnightMoveScan.Data5
import Canon.Lemmas.Knot.KnightMoveScan.Data6
import Canon.Lemmas.Knot.KnightMoveScan.Masks

/-!
# Equations of step 20 of the scan of the diagram with 38 crossings

The equations of the new generators and of the pivots of one step, checked by computation.
-/

namespace Knot

namespace KnightMoveScan

open KhovanovB KhovanovB.ColourScan

set_option maxRecDepth 100000
-- The checks are long computations in the kernel.
set_option maxHeartbeats 6000000

/-- The equations of the new generators of step 20 hold. -/
theorem chainOK_step20 :
    (List.range stage21.size).all (step20.chainOK stage20 stage21 step20Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 32 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 29 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 34 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 41 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 26 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 24 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 30 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 27 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 22 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 25 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 31 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

/-- The boundaries of the pivots of step 20 hold. -/
theorem pivotOK_step20 :
    (List.range step20.numPivots).all (step20.pivotOK stage20 step20Keep) = true :=
  (all_range_of_range' <|
    all_range'_split 101 (by decide +kernel) (by decide +kernel) <|
    all_range'_split 77 (by decide +kernel) (by decide +kernel) <|
    by decide +kernel)

end KnightMoveScan

end Knot
