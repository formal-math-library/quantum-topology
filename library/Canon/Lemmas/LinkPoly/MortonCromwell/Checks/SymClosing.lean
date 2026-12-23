import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.SymCrossing
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.SymClosing

/-!
# Relations between the tables of the colour `sym`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The two tables of the crossing on the colour are inverse. -/
theorem symCross_inv_checked :
    checkCols 101 9
      (fun j => app 101 400
        (tableCol Tables.symCross 20)
        ((tableCol Tables.symCrossInv 20) j))
      (fun j => [(j, 1)])
      0 400 = true := by
  decide +kernel

/-- The square of the crossing. -/
theorem symCrossSq_checked :
    checkCols 101 9
      (fun j => app 101 400
        (tableCol Tables.symCross 20)
        ((tableCol Tables.symCross 20) j))
      (fun j => (tableCol Tables.symCrossSq 20) j)
      0 400 = true := by
  decide +kernel

/-- The square of the inverse crossing. -/
theorem symCrossInvSq_checked :
    checkCols 101 9
      (fun j => app 101 400
        (tableCol Tables.symCrossInv 20)
        ((tableCol Tables.symCrossInv 20) j))
      (fun j => (tableCol Tables.symCrossInvSq 20) j)
      0 400 = true := by
  decide +kernel

/-- The square of the inverse crossing is zero at the places `282` and `305` of its diagonal, which
its table therefore leaves out. -/
theorem symCrossInvSq_diagonal_eq_zero :
    ∀ j ∈ [282, 305], vec 101 (app 101 400 (tableCol Tables.symCrossInv 20)
      ((tableCol Tables.symCrossInv 20) j)) j = 0 := by
  intro j hj
  have hj' : j < 400 := by
    revert j
    decide
  rw [of_checkCols symCrossInvSq_checked j (Nat.zero_le _) (by omega)]
  revert j
  decide +kernel

/-- The closed middle piece commutes with the crossing. -/
theorem symClosed_comm_checked :
    checkCols 101 9
      (fun j => app 101 400
        (tableCol Tables.symClosed 20)
        ((tableCol Tables.symCross 20) j))
      (fun j => app 101 400
        (tableCol Tables.symCross 20)
        ((tableCol Tables.symClosed 20) j))
      0 400 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
