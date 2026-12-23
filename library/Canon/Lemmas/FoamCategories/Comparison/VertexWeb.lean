/-
The web of one trivalent vertex.
-/
import Canon.FoamCategories.MarkedWeb
import Mathlib.Data.Fin.VecNotation

/-!
# The web of a vertex

* `FoamCat.vertexWeb`: a vertex between two alphabets of `a` and `c` variables and one of `a + c`.
-/

namespace FoamCat

/-- The web of a vertex: if `split` is true the segment `2` enters and the segments `0`, `1`
leave, the left one first, and otherwise these two enter and the segment `2` leaves. -/
@[reducible] def vertexWeb (a c : ℕ) (split : Bool) : MarkedWeb (Fin 3) ![a, c, a + c] where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := if split then [Sum.inl 0, Sum.inl 1] else [Sum.inl 2]
  ins _ := if split then [Sum.inl 2] else [Sum.inl 0, Sum.inl 1]
  outs_ne_nil _ := by cases split <;> simp
  ins_ne_nil _ := by cases split <;> simp
  balanced _ := by cases split <;> simp
  outs_nodup := by cases split <;> simp
  ins_nodup := by cases split <;> simp
  inner_mem s := s.elim
  boundary_mem b := by cases split <;> fin_cases b <;> simp

end FoamCat
