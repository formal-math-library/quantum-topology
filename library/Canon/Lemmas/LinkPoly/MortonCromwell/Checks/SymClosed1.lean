import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.SymCrossing
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.SymClosing

/-!
# The closed middle piece on the colour `sym`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The closed middle piece, for the columns from 100. -/
theorem symClosed_checked1 :
    checkCols 101 9
      (fun j => closeWithCol 20 (tableCol Tables.symCrossSq 20)
        (tableCol Tables.symPre 20) j)
      (fun j => (tableCol Tables.symClosed 20) j)
      100 100 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
