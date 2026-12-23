import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Tables.HookCrossing

/-!
# The crossing of two cables on the colour `hook`, checked by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

/-- The crossing of two cables carries the pairs of vectors of the colour `hook` to the combinations
of the table, for the columns from 100. -/
theorem hookCross_checked1 :
    checkCols 101 12
      (fun j => (crossSides basisCol 0 20 cableLetters (tableCol Tables.hookCross 20) j).1)
      (fun j => (crossSides basisCol 0 20 cableLetters (tableCol Tables.hookCross 20) j).2)
      100 100 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
