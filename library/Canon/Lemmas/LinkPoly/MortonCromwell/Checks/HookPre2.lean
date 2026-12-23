import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookCrossing
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookClosing

/-!
# The first stage of closing on the colour `hook`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The first stage of closing the middle piece, for the columns from 200. -/
theorem hookPre_checked2 :
    checkCols 101 9
      (fun j => preCloseCol 20 (fun x => colourWeight (0 + x))
        (tableCol Tables.hookCrossInvSq 20)
        (tableCol Tables.hookCrossInv 20) j)
      (fun j => (tableCol Tables.hookPre 20) j)
      200 100 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
