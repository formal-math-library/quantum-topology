/-
The boundary curves of product discs on the surface of a combinatorial map.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Cells
import Canon.Lemmas.Jordan.Theta

/-!
# Product curves

The faces of a map are coloured white and shaded.  The boundary curve of a product disc runs in the
shaded faces, from one vertex to another and back.

## Main definitions

* `FurtherTheory.MapSurface.IsProductCurve`: the boundary curves of essential product discs.
* `FurtherTheory.MapSurface.Joins`: the two vertices through which a curve passes.
-/

open Set

namespace FurtherTheory.MapSurface

variable {Dart Vertex Edge White Shaded : Type*} [Finite Dart]
  {P : CombinatorialMapB Dart Vertex Edge (White ⊕ Shaded)}

/-- The boundary curve of an essential product disc: it runs in the shaded faces through two
vertices, and there are white faces on both of its sides. -/
structure IsProductCurve (c : Set (Surface P)) : Prop where
  /-- It is a simple closed curve. -/
  isJordanCurve : Jordan.IsJordanCurve c
  /-- It runs in the shaded part. -/
  subset_shadedPart : c ⊆ shadedPart P
  /-- It passes through two vertices. -/
  ncard_eq : {v | vertex P v ∈ c}.ncard = 2
  /-- There are white faces on both sides. -/
  inter_nonempty : ∀ b ∉ c, (connectedComponentIn cᶜ b ∩ whitePart P).Nonempty

/-- The curve `c` **joins** the two vertices of the pair `s`. -/
def Joins (c : Set (Surface P)) (s : Sym2 Vertex) : Prop := ∀ v, vertex P v ∈ c ↔ v ∈ s

end FurtherTheory.MapSurface
