/-
Spheres with a common graph.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.SphereNet

/-!
# Spheres with a common graph

Two triangulations of a sphere can agree on a graph that contains the walls, while the regions
between its edges are divided differently.

## Main definitions

* `FurtherNotions.RTDefect.HaveCommonGraph K R G`: the edges `G` join all vertices of the sphere `K` and
  are edges of the sphere `R` too.
-/

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

namespace FurtherNotions.RTDefect

open Classical in
/-- The sphere `R` has all vertices of `K` and the edges `G` between them, which contain the walls
of both spheres and have the same order around every vertex. -/
structure HaveCommonGraph {L : Fin 4 → Type*} (K R : StratifiedComplex L 1) (G : Set (Finset ℕ)) :
    Prop where
  subset : K.vertices ⊆ R.vertices
  label_vertex : ∀ v ∈ K.vertices, R.label {v} = K.label {v} ∧ R.orient {v} = K.orient {v}
  label_edge : ∀ v u, v ≠ u → {v, u} ∈ G → {v, u} ∈ K.faces ∧ R.label {v, u} = K.label {v, u} ∧
    R.orient {v, u} = K.orient {v, u}
  mem_of_isWallEdge : ∀ v u, IsWallEdge K v u ∨ IsWallEdge R v u → {v, u} ∈ G
  /-- The points of lines are vertices of `K`. -/
  mem_of_label : ∀ v x, R.label {v} = some ⟨1, x⟩ → v ∈ K.vertices
  connected : ∀ s : Set ℕ, (∀ v u, {v, u} ∈ G → v ∈ s → u ∈ s) → ∀ v ∈ K.vertices, v ∈ s →
    K.vertices ⊆ s
  exists_isStar : ∀ v ∈ K.vertices, ∃ l l', IsStar K v l ∧ IsStar R v l' ∧
    l.filter (fun u => {v, u} ∈ G) = l'.filter fun u => {v, u} ∈ G

end FurtherNotions.RTDefect
