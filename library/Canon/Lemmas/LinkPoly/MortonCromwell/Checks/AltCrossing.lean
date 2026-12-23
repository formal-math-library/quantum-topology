import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.Alt

/-!
# The crossing of two cables on the colour `alt`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The crossing of two cables carries the pairs of vectors of the colour `alt` to the combinations
of the table, for the columns from 0. -/
theorem altCross_checked :
    checkCols 101 12
      (fun j => (crossSides basisCol 60 4 cableLetters (tableCol Tables.altCross 4) j).1)
      (fun j => (crossSides basisCol 60 4 cableLetters (tableCol Tables.altCross 4) j).2)
      0 16 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
