/-
The Tutte sum of a multigraph with classes after every edge is replaced by parallel edges.
-/
import Canon.Lemmas.Graph.Classed.Double
import Canon.Lemmas.Graph.Classed.Iterate

/-!
# Thickening a multigraph with classes

* `Graph.Classed.tutteSum_thicken`: if every edge of class `c` of a multigraph with classes is
  replaced by `k c` parallel edges, all with the pair of weights `W c`, the Tutte sum is that of
  the graph before with the weights of every edge of class `c` composed `k c` times in parallel.

This is the iteration (`Graph.Classed.tutteSum_foldl_iterate`) of the step that puts a second
edge beside an edge (`Graph.Classed.tutteSum_double`).
-/

namespace Graph

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The composition in parallel of two pairs of weights does not depend on their order. -/
theorem parWeight_comm (b : R) (w w' : R × R) : parWeight b w w' = parWeight b w' w := by
  refine Prod.ext ?_ ?_
  · change w.1 * w'.2 + w.2 * w'.1 + (b - 1) * w.1 * w'.1 =
      w'.1 * w.2 + w'.2 * w.1 + (b - 1) * w'.1 * w.1
    ring
  · change w.2 * w'.2 = w'.2 * w.2
    ring

namespace Classed

/-- A second edge beside the `i`-th keeps the classes of the edges and has the class of the
`i`-th. -/
theorem map_snd_double (i : ℕ) (G : Classed r) :
    (G.double i).2.map Prod.snd = G.2.map Prod.snd ++ ((G.2.map Prod.snd)[i]?).toList := by
  rw [double, List.map_append, List.getElem?_map]
  cases G.2[i]? <;> rfl

/-- **Thickening.**  Every edge of class `c` replaced by `k c` parallel edges, all edges with
the weights of their classes: the Tutte sum of the graph before with the weights composed
`k c` times in parallel. -/
theorem tutteSum_thicken (a b : R) (G : Classed r) (k : Fin r → ℕ) (W : Fin r → R × R) :
    tutteSum a b (G.thicken k).edges ((G.thicken k).weight W) =
      tutteSum a b G.edges (G.weight fun c => (parWeight b (W c))^[k c - 1] (W c)) := by
  have h := tutteSum_foldl_iterate (op := double) (comp := parWeight b) a b map_snd_double
    (fun i H hi w => tutteSum_double a b H hi w) G k W
  have hcomm : ∀ c, (fun x => parWeight b x (W c)) = parWeight b (W c) := fun c =>
    funext fun x => parWeight_comm b x (W c)
  simp only [hcomm] at h
  exact h

end Classed

end Graph
