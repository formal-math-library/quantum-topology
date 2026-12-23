/-
The gluing map of a plumbing in the construction of embedded discs.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopySets
import Canon.Published3.FourManifold.PlumbingSwap

/-!
# The plumbing map

The construction of copies of the stages of a tower changes coordinates at a double point from one
sheet to the other. This is the plumbing map.
-/

namespace Published3.Links.PlumbingSwap

/-- **The plumbing map.**  The change of coordinates from one sheet at a double point to the other
is the plumbing map of the sign of the double point. -/
theorem plumbingSwap_eq (s : Bool) : ⇑(plumbingSwap s) = DiscEmbedding.plumbSwap s := by
  ext1 u
  cases s <;> rfl

end Published3.Links.PlumbingSwap
