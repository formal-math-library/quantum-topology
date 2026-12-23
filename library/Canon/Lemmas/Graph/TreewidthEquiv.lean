import Canon.Graph.Treewidth

/-!
# The treewidth is an invariant of isomorphism

A bijection of the vertices of two multigraphs that carries vertices to vertices and adjacent
vertices to adjacent vertices, in both directions, carries the tree decompositions of the first
to those of the second without changing their widths.

* `Graph.TreeDecomposition.mapEquiv`: the image of a tree decomposition under such a bijection.
* `Graph.treewidth_eq_of_equiv`: the two graphs have the same treewidth.
-/

namespace Graph

open scoped Graph

variable {α α' β β' : Type*} {G : Graph α β} {G' : Graph α' β'}

namespace TreeDecomposition

variable {ι : Type*}

/-- The image of a tree decomposition under a bijection `e` of the vertices that carries the
vertices of `G` onto those of `G'` and the pairs of adjacent vertices of `G` onto those of `G'`:
the same tree, with the images of the bags. -/
def mapEquiv (T : G.TreeDecomposition ι) (e : α ≃ α') (hV : ∀ x, x ∈ V(G) ↔ e x ∈ V(G'))
    (hadj : ∀ x y, G.Adj x y ↔ G'.Adj (e x) (e y)) : G'.TreeDecomposition ι where
  tree := T.tree
  isTree := T.isTree
  bag i := (T.bag i).map e.toEmbedding
  bag_subset i := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx')
    exact (hV x).1 (T.bag_subset i (Finset.mem_coe.2 hx))
  exists_mem_bag := by
    intro v' hv'
    have hv : e.symm v' ∈ V(G) := (hV _).2 (by rwa [e.apply_symm_apply])
    obtain ⟨i, hi⟩ := T.exists_mem_bag _ hv
    exact ⟨i, Finset.mem_map.2 ⟨e.symm v', hi, e.apply_symm_apply v'⟩⟩
  exists_bag_of_isLink := by
    intro f x' y' h
    have h' : G.Adj (e.symm x') (e.symm y') :=
      (hadj _ _).2 (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact ⟨f, h⟩)
    obtain ⟨f', hf'⟩ := h'
    obtain ⟨i, hx, hy⟩ := T.exists_bag_of_isLink hf'
    exact ⟨i, Finset.mem_map.2 ⟨_, hx, e.apply_symm_apply x'⟩,
      Finset.mem_map.2 ⟨_, hy, e.apply_symm_apply y'⟩⟩
  preconnected v' := by
    have hs : {i | v' ∈ (T.bag i).map e.toEmbedding} = {i | e.symm v' ∈ T.bag i} := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [e.symm_apply_apply]
      · intro h
        exact ⟨_, h, e.apply_symm_apply v'⟩
    rw [hs]
    exact T.preconnected (e.symm v')

/-- The image of a tree decomposition under a bijection of the vertices has the same width. -/
theorem width_mapEquiv [Fintype ι] (T : G.TreeDecomposition ι) (e : α ≃ α')
    (hV : ∀ x, x ∈ V(G) ↔ e x ∈ V(G')) (hadj : ∀ x y, G.Adj x y ↔ G'.Adj (e x) (e y)) :
    (T.mapEquiv e hV hadj).width = T.width := by
  simp [width, mapEquiv]

end TreeDecomposition

/-- **The treewidth is an invariant of isomorphism.**  Two multigraphs whose vertices correspond
under a bijection that carries vertices to vertices and adjacent vertices to adjacent vertices,
in both directions, have the same treewidth.  The edges need not correspond: loops and the
number of parallel edges do not matter. -/
theorem treewidth_eq_of_equiv (e : α ≃ α') (hV : ∀ x, x ∈ V(G) ↔ e x ∈ V(G'))
    (hadj : ∀ x y, G.Adj x y ↔ G'.Adj (e x) (e y)) : G.treewidth = G'.treewidth := by
  have hV' : ∀ x', x' ∈ V(G') ↔ e.symm x' ∈ V(G) := fun x' => by
    rw [hV, e.apply_symm_apply]
  have hadj' : ∀ x' y', G'.Adj x' y' ↔ G.Adj (e.symm x') (e.symm y') := fun x' y' => by
    rw [hadj, e.apply_symm_apply, e.apply_symm_apply]
  have hs : {w | ∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = w} =
      {w | ∃ (n : ℕ) (T : G'.TreeDecomposition (Fin n)), T.width = w} := by
    ext w
    constructor
    · rintro ⟨n, T, rfl⟩
      exact ⟨n, T.mapEquiv e hV hadj, T.width_mapEquiv e hV hadj⟩
    · rintro ⟨n, T, rfl⟩
      exact ⟨n, T.mapEquiv e.symm hV' hadj', T.width_mapEquiv e.symm hV' hadj'⟩
  unfold treewidth
  rw [hs]

end Graph
