import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.Alt

/-!
# Relations between the tables of the colour `alt`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The two tables of the crossing on the colour are inverse. -/
theorem altCross_inv_checked :
    checkCols 101 4
      (fun j => app 101 16
        (tableCol Tables.altCross 4)
        ((tableCol Tables.altCrossInv 4) j))
      (fun j => [(j, 1)])
      0 16 = true := by
  decide +kernel

/-- The square of the crossing. -/
theorem altCrossSq_checked :
    checkCols 101 4
      (fun j => app 101 16
        (tableCol Tables.altCross 4)
        ((tableCol Tables.altCross 4) j))
      (fun j => (tableCol Tables.altCrossSq 4) j)
      0 16 = true := by
  decide +kernel

/-- The square of the inverse crossing. -/
theorem altCrossInvSq_checked :
    checkCols 101 4
      (fun j => app 101 16
        (tableCol Tables.altCrossInv 4)
        ((tableCol Tables.altCrossInv 4) j))
      (fun j => (tableCol Tables.altCrossInvSq 4) j)
      0 16 = true := by
  decide +kernel

/-- The first stage of closing the middle piece. -/
theorem altPre_checked :
    checkCols 101 4
      (fun j => preCloseCol 4 (fun x => colourWeight (60 + x))
        (tableCol Tables.altCrossInvSq 4)
        (tableCol Tables.altCrossInv 4) j)
      (fun j => (tableCol Tables.altPre 4) j)
      0 16 = true := by
  decide +kernel

/-- The closed middle piece. -/
theorem altClosed_checked :
    checkCols 101 4
      (fun j => closeWithCol 4 (tableCol Tables.altCrossSq 4)
        (tableCol Tables.altPre 4) j)
      (fun j => (tableCol Tables.altClosed 4) j)
      0 16 = true := by
  decide +kernel

/-- The closed middle piece commutes with the crossing. -/
theorem altClosed_comm_checked :
    checkCols 101 4
      (fun j => app 101 16
        (tableCol Tables.altClosed 4)
        ((tableCol Tables.altCross 4) j))
      (fun j => app 101 16
        (tableCol Tables.altCross 4)
        ((tableCol Tables.altClosed 4) j))
      0 16 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
