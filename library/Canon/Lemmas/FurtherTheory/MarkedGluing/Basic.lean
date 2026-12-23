/-
Numbered gluings of tetrahedra with marked edges.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Gluings of tetrahedra with marked edges

A finite family of tetrahedra is glued along faces, and some edges are marked.  The data are finite
tables, so that relations between two gluings can be decided.

## Main definitions

* `FurtherTheory.MarkedGluing`: the data.
* `FurtherTheory.MarkedGluing.Space`: the glued space.
* `FurtherTheory.MarkedGluing.markedSet`: the union of the marked edges in it.
* `FurtherTheory.MarkedGluing.IsPaired`: faces are glued in pairs.
-/

noncomputable section

open Set

namespace FurtherTheory

/-- Numbered tetrahedra with the gluings of their faces, the face `a` being opposite to the
corner `a`, and marked edges. -/
structure MarkedGluing (n : ℕ) where
  /-- The tetrahedron across a face. -/
  next : Fin n → Fin 4 → Fin n
  /-- Where the corners go across a face. -/
  perm : Fin n → Fin 4 → Fin 4 → Fin 4
  /-- Whether the edge between two corners is marked. -/
  mark : Fin n → Fin 4 → Fin 4 → Bool

namespace MarkedGluing

variable {n : ℕ} (G : MarkedGluing n)

/-- A point of a face is glued to the point across with the same weights at the corners. -/
def Glue (p q : Fin n × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ a, p.2.1 a = 0 ∧ q.1 = G.next p.1 a ∧ ∀ c, q.2.1 (G.perm p.1 a c) = p.2.1 c

/-- The glued space. -/
abbrev Space : Type := Quot G.Glue

/-- The union of the marked edges. -/
def markedSet : Set G.Space :=
  {z | ∃ (t : Fin n) (x : stdSimplex ℝ (Fin 4)) (a b : Fin 4), G.mark t a b = true ∧
    (∀ c, c ≠ a → c ≠ b → x.1 c = 0) ∧ z = Quot.mk _ (t, x)}

/-- Faces are glued in pairs. -/
def IsPaired : Prop :=
  ∀ t a, G.next (G.next t a) (G.perm t a a) = t ∧
    ∀ c, G.perm (G.next t a) (G.perm t a a) (G.perm t a c) = c

end MarkedGluing

end FurtherTheory

end
