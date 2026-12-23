import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.SymCrossing

/-!
# The crossing of two cables on the colour `sym`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The crossing of two cables carries the pairs of vectors of the colour `sym` to the combinations
of the table, for the columns from 300. -/
theorem symCross_checked3 :
    checkCols 101 12
      (fun j => (crossSides basisCol 40 20 cableLetters (tableCol Tables.symCross 20) j).1)
      (fun j => (crossSides basisCol 40 20 cableLetters (tableCol Tables.symCross 20) j).2)
      300 100 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
