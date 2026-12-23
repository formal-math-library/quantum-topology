import Canon.Lemmas.Graph.Classed.Stretch
import Canon.Lemmas.Graph.Classed.Thicken
import Canon.Lemmas.Graph.Classed.TutteSum

/-!
# Uniform moves of a multigraph with classes

A list of uniform moves replaces every edge of a multigraph by parallel edges or by a path,
one move after the other (`Graph.Classed.move`). The value of the Tutte polynomial of the moved
graph is the Tutte sum of the graph before, every edge with the pair of weights
`Graph.moveWeight` that the moves compose from `(1, 1)`.

* `Graph.Classed.tutteSum_move`: the Tutte sum of the moved graph with the same weights on
  all edges.
* `Graph.Classed.aeval_tuttePolynomialB_move`: the value of the Tutte polynomial of the moved
  graph.
-/

namespace Graph

open MvPolynomial

variable {R : Type*} [CommRing R] {r : ℕ}

namespace Classed

/-- The Tutte sum of a multigraph with classes whose classes all have the weights `ω` is the
Tutte sum with the weights `ω` on every edge. -/
theorem tutteSum_weight_const (a b : R) (G : Classed r) (ω : R × R) :
    tutteSum a b G.edges (G.weight fun _ => ω) = tutteSum a b G.edges fun _ => ω :=
  tutteSum_congr a b G.edges fun i hi => by
    rw [edges, List.length_map] at hi
    simp [weight, hi]

/-- A list of uniform moves, every edge of the moved graph with the weights `ω`: the Tutte sum
is that of the graph before, every edge with the weights that the moves compose from `ω`, the
last move first. -/
theorem tutteSum_move (a b : R) (L : List (Bool × ℕ)) (G : Classed r) (ω : R × R) :
    tutteSum a b (G.move L).edges (fun _ => ω) = tutteSum a b G.edges fun _ =>
      L.foldr (fun op w =>
        if op.1 then (serWeight a w)^[op.2 - 1] w else (parWeight b w)^[op.2 - 1] w) ω := by
  induction L generalizing G with
  | nil => rfl
  | cons op L ih =>
    obtain ⟨o, k⟩ := op
    cases o
    · have hm : G.move ((false, k) :: L) = (G.thicken fun _ => k).move L := rfl
      rw [hm, ih, ← tutteSum_weight_const, tutteSum_thicken, tutteSum_weight_const]
      rfl
    · have hm : G.move ((true, k) :: L) = (G.stretch fun _ => k).move L := rfl
      rw [hm, ih, ← tutteSum_weight_const, tutteSum_stretch, tutteSum_weight_const]
      rfl

/-- A list of uniform moves: the value of the Tutte polynomial of the moved graph is the Tutte
sum of the graph before with the pair of weights `Graph.moveWeight` of the moves on every
edge. -/
theorem aeval_tuttePolynomialB_move (a b : R) (G : Classed r) (L : List (Bool × ℕ)) :
    aeval ![a, b] (Code.toGraph (G.move L).edges).tuttePolynomialB =
      tutteSum a b G.edges fun _ => moveWeight a b L := by
  rw [aeval_tuttePolynomialB_toGraph, tutteSum_move]
  rfl

end Classed

end Graph
