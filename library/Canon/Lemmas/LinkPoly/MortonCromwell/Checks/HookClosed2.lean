import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookCrossing
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookClosing

/-!
# The closed middle piece on the colour `hook`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The closed middle piece, for the columns from 200. -/
theorem hookClosed_checked2 :
    checkCols 101 9
      (fun j => closeWithCol 20 (tableCol Tables.hookCrossSq 20)
        (tableCol Tables.hookPre 20) j)
      (fun j => (tableCol Tables.hookClosed 20) j)
      200 100 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
