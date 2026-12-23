import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookCrossing
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookClosing

/-!
# Relations between the tables of the colour `hook`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The two tables of the crossing on the colour are inverse. -/
theorem hookCross_inv_checked :
    checkCols 101 9
      (fun j => app 101 400
        (tableCol Tables.hookCross 20)
        ((tableCol Tables.hookCrossInv 20) j))
      (fun j => [(j, 1)])
      0 400 = true := by
  decide +kernel

/-- The square of the crossing. -/
theorem hookCrossSq_checked :
    checkCols 101 9
      (fun j => app 101 400
        (tableCol Tables.hookCross 20)
        ((tableCol Tables.hookCross 20) j))
      (fun j => (tableCol Tables.hookCrossSq 20) j)
      0 400 = true := by
  decide +kernel

/-- The square of the inverse crossing. -/
theorem hookCrossInvSq_checked :
    checkCols 101 9
      (fun j => app 101 400
        (tableCol Tables.hookCrossInv 20)
        ((tableCol Tables.hookCrossInv 20) j))
      (fun j => (tableCol Tables.hookCrossInvSq 20) j)
      0 400 = true := by
  decide +kernel

/-- The closed middle piece conjugated by the crossing, minus itself. -/
theorem hookDiff_checked :
    checkCols 101 9
      (fun j => app 101 400 (tableCol Tables.hookCrossInv 20)
        (norm 101 9 (app 101 400 (tableCol Tables.hookClosed 20)
          ((tableCol Tables.hookCross 20) j))))
      (fun j => (tableCol Tables.hookDiff 20) j ++
        (tableCol Tables.hookClosed 20) j)
      0 400 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
