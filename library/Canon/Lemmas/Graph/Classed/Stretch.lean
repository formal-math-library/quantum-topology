import Canon.Lemmas.Graph.Classed.Iterate
import Canon.Lemmas.Graph.Classed.Subdivide

/-!
# A path in place of every edge of a class

Every edge of class `c` of a multigraph with classes is replaced by a path of `k c` edges
(`Graph.Classed.stretch`) by cutting it in two `k c - 1` times. The Tutte sum of the result,
all edges with the weights of their classes, is the Tutte sum of the graph before with the
weights of every class composed `k c` times in series.

* `Graph.serWeight_comm`: the composition in series does not depend on the order.
* `Graph.Classed.map_snd_subdivide`: the classes of the edges after an edge is cut in two.
* `Graph.Classed.tutteSum_stretch`: the Tutte sum of the graph with paths.
-/

namespace Graph

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The pair of weights of two edges in series does not depend on the order of the two
edges. -/
theorem serWeight_comm (a : R) (w w' : R × R) : serWeight a w w' = serWeight a w' w := by
  simp only [serWeight, Prod.mk.injEq]
  constructor <;> ring

namespace Classed

/-- Cutting the `i`-th edge in two keeps the classes of the edges and gives the new last edge
the class of the `i`-th edge; without an `i`-th edge nothing changes. -/
theorem map_snd_subdivide (i : ℕ) (G : Classed r) :
    (G.subdivide i).2.map Prod.snd =
      G.2.map Prod.snd ++ ((G.2.map Prod.snd)[i]?).toList := by
  unfold subdivide
  split
  · next h => simp [h]
  · next e h =>
    have hi : i < (G.2.map Prod.snd).length := by
      simpa using (List.getElem?_eq_some_iff.1 h).1
    have he : (G.2.map Prod.snd)[i] = e.2 := by
      simp [(List.getElem?_eq_some_iff.1 h).2]
    have hf : (Prod.snd ∘ fun e' : (Fin G.1 × Fin G.1) × Fin r =>
        ((e'.1.1.castSucc, e'.1.2.castSucc), e'.2)) = Prod.snd := rfl
    simp only [List.map_append, List.map_set, List.map_map, List.map_cons, List.map_nil,
      List.getElem?_map, h, Option.map_some, Option.toList_some]
    rw [hf, ← he, List.set_getElem_self]

/-- Every edge of class `c` replaced by a path of `k c` edges, all edges with the weights of
their classes: the Tutte sum is that of the graph before, the weights of every edge of class
`c` composed `k c` times in series. -/
theorem tutteSum_stretch (a b : R) (G : Classed r) (k : Fin r → ℕ) (W : Fin r → R × R) :
    tutteSum a b (G.stretch k).edges ((G.stretch k).weight W) =
      tutteSum a b G.edges (G.weight fun c => (serWeight a (W c))^[k c - 1] (W c)) := by
  have h := tutteSum_foldl_iterate a b map_snd_subdivide
    (fun i H hi w => tutteSum_subdivide a b H hi w) G k W
  have hc : (fun c => (fun x => serWeight a x (W c))^[k c - 1] (W c)) =
      fun c => (serWeight a (W c))^[k c - 1] (W c) := by
    funext c
    rw [show (fun x => serWeight a x (W c)) = serWeight a (W c) from
      funext fun x => serWeight_comm a x (W c)]
  rw [hc] at h
  exact h

end Classed

end Graph
