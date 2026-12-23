import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.SymCrossing
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.SymClosing

/-!
# The first stage of closing on the colour `sym`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The first stage of closing the middle piece, for the columns from 300. -/
theorem symPre_checked3 :
    checkCols 101 9
      (fun j => preCloseCol 20 (fun x => colourWeight (40 + x))
        (tableCol Tables.symCrossInvSq 20)
        (tableCol Tables.symCrossInv 20) j)
      (fun j => (tableCol Tables.symPre 20) j)
      300 100 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
