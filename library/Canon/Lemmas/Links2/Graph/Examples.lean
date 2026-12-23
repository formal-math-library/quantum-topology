import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

/-!
# Some small graphs

Roses, a triangle, a segment and two points, as graphs given by their oriented edges.
-/

namespace Published2.Graph

/-- The rose with a petal for each `i`: the oriented edge `(i, true)` runs along the petal in one
direction and `(i, false)` in the other. -/
def rose (ι : Type*) : LinkGraph Unit (ι × Bool) where
  reverse e := (e.1, !e.2)
  reverse_reverse e := by simp
  reverse_ne e h := by simpa using congrArg Prod.snd h
  target _ := ()

/-- The triangle: the edge `i` runs from the vertex `i` to the vertex `i + 1`, and `(i, true)` is
the edge `i` in this direction, `(i, false)` in the other. -/
def triangle : LinkGraph (Fin 3) (Fin 3 × Bool) where
  reverse e := (e.1, !e.2)
  reverse_reverse e := by simp
  reverse_ne e h := by simpa using congrArg Prod.snd h
  target e := if e.2 then e.1 + 1 else e.1

/-- The segment: two vertices joined by one edge; the oriented edge `b` ends at the vertex `b`. -/
def segment : LinkGraph Bool Bool where
  reverse e := !e
  reverse_reverse := by simp
  reverse_ne := by simp
  target e := e

/-- Two vertices without edges. -/
def twoPoints : LinkGraph Bool Empty where
  reverse e := e
  reverse_reverse _ := rfl
  reverse_ne e := Empty.elim e
  target e := Empty.elim e

end Published2.Graph
