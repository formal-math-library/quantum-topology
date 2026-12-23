import Canon.Lemmas.KnotFloer.HatCone.Column
import Canon.Published2.KnotComplex.Column

/-!
# The column of a knot complex

## Main results

* `Published3.Links.HatRegion.column_eq`: the basis elements on the column `i = 0` of the proofs are
  the generators of the official filtered complex.
* `Published3.Links.HatRegion.mem_columnPart_iff`: those on the part `j ≤ m` of the column are the
  generators of its level `m`.
-/

open KnotFloer

namespace Published3.Links.HatRegion

variable {G : Type} (C : KnotComplex G)

/-- **The hat complex.** -/
theorem column_eq :
    regionBasis C.alexander HatCone.column = (Published2.KnotComplex.column C).Generator :=
  rfl

/-- **The levels of its filtration.** -/
theorem mem_columnPart_iff (m : ℤ) (p : (Published2.KnotComplex.column C).Generator) :
    p.1 ∈ regionBasis C.alexander (HatCone.columnPart m) ↔
      (Published2.KnotComplex.column C).level p ≤ m :=
  ⟨fun h => h.2, fun h => ⟨p.2, h⟩⟩

end Published3.Links.HatRegion
