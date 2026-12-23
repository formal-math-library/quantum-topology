import Canon.Lemmas.LowDimensionalTopology.MoveBound.GridTilt
import Canon.Published3.Grid.Crossing

/-!
# The crossings of a grid diagram

A crossing of a grid diagram is named by its column and its row. The row can be given by its number
or by the column of its `O`. The two sets of crossings correspond.

* `Published.Links.GridCrossing.map_crossings`: the bijection between the two sets.
-/

namespace Published.Links.GridCrossing

open LowDimensionalTopology

/-- The set of crossings `LowDimensionalTopology.GridTilt.crossings G` names a row by the column `j` of its
`O`. When `j` is replaced by the number `G.O j` of the row, it becomes the set of the official
crossings `Published3.Grid.IsCrossing G`. -/
theorem map_crossings {n : ℕ} (G : Grid.Diagram n) :
    (GridTilt.crossings G).map ((Equiv.refl _).prodCongr G.O).toEmbedding =
      ({p | Published3.Grid.IsCrossing G p.1 p.2} : Finset (Fin n × Fin n)) := by
  ext ⟨i, r⟩
  obtain ⟨j, rfl⟩ := G.O.surjective r
  have hj : G.O.symm (G.O j) = j := G.O.symm_apply_apply j
  have hn : G.next j = G.X.symm (G.O j) := rfl
  rw [Finset.mem_map_equiv, GridTilt.crossings, Finset.mem_filter_univ, Finset.mem_filter_univ]
  simp only [Published3.Grid.IsCrossing, Set.uIoo, Set.mem_Ioo, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply, hj, hn]
  tauto

end Published.Links.GridCrossing
