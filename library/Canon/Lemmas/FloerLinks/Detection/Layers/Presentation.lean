/-
A link presented by a lattice curve with layers of squares exact on both sides.
-/
import Canon.Grid.Link
import Canon.Lemmas.Grid.CubicalTiles.ExactSides

/-!
# Layered presentations of links

A *layered presentation* of a link (`FloerLinks.Detection.LayeredPresentation`) is what the
geometry of a taut hierarchy gives to the counts of states: a lattice curve recorded by a grid
diagram of the link and layers of distinct squares with all vertices on the curve, exact on both
sides in a box.  With `R` squares of level `0`, `n` columns and `l` components its *double
grading* is `R - n + l`: for a knot and a Seifert surface of least genus this is twice the genus.
-/

open scoped Manifold
open Grid Grid.Cubical Metric

namespace FloerLinks.Detection

variable {l : ℕ}

/-- A lattice curve recorded by a diagram of the link, with layers of squares exact on both
sides. -/
structure LayeredPresentation
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) where
  /-- The size of the diagram. -/
  size : ℕ
  /-- The diagram. -/
  diagram : Grid.Diagram size
  /-- The diagram presents the link. -/
  presents : diagram.Presents L
  /-- The vertices of the columns. -/
  cols : Fin size → Vertex
  /-- The vertices of the rows. -/
  rows : Fin size → Vertex
  /-- The vertices of the curve. -/
  curve : Finset Vertex
  /-- The successor along the curve. -/
  next : Equiv.Perm Vertex
  /-- The successor moves along a curve. -/
  isCurve : IsCurve curve next
  /-- The diagram records the curve. -/
  records : Records diagram cols rows curve next
  /-- The number of squares. -/
  numSquares : ℕ
  /-- The squares. -/
  square : Fin numSquares → Square
  /-- The signs of the squares. -/
  sign : Fin numSquares → ℤˣ
  /-- The weights of the squares. -/
  weight : Fin numSquares → ℤ
  /-- The levels of the squares. -/
  level : Fin numSquares → ℕ
  /-- The squares are layers with all vertices on the curve. -/
  chain : IsLayeredChain curve next square sign weight level
  /-- The squares are different. -/
  injective : Function.Injective square
  /-- The least corner of the box. -/
  lo : Vertex
  /-- The greatest corner of the box. -/
  hi : Vertex
  /-- The box is solid. -/
  solid : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z
  /-- The curve lies in the box. -/
  mem_box : ∀ v ∈ curve, v ∈ box lo hi
  /-- The squares are inside the box. -/
  inner : ∀ t, (square t).IsInner lo hi
  /-- Every odd vertex of the curve is the row end of a square. -/
  used : ∀ v ∈ curve, v.level % 2 = 1 → ∃ t, (square t).IsRowEnd v
  /-- The squares are exact on their negative side. -/
  exact_neg : IsExactSide lo hi square sign
  /-- The squares are exact on their positive side. -/
  exact_pos : IsExactSide lo hi square fun t => -sign t

/-- The number of squares of level `0` less the number of columns plus the number of
components. -/
def LayeredPresentation.doubleGrading
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (P : LayeredPresentation L) : ℤ :=
  ((Finset.univ.filter fun t => P.level t = 0).card : ℤ) - P.size + l

end FloerLinks.Detection
