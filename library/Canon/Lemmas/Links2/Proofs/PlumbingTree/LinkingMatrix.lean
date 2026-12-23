/-
The matrix of a framed tree of meridians is the linking matrix of a plumbing tree.
-/
import Canon.GukovManolescu.Plumbing
import Canon.Lemmas.Aarhus.TreeMatrix

/-!
# The matrix of a framed tree as the linking matrix of a plumbing graph

`Aarhus.treeMatrix par a` is the matrix of the tree on the vertices `0, …, N` in which the vertex
`j + 1` is joined to the vertex `par j ≤ j`, with the framings `a` on the diagonal.  The official
notion is the linking matrix `Plumbing.Graph.linkingMatrix` of a plumbing graph.

## Main results

* `Published2.Links.PlumbingTree.treeMatrix_eq_linkingMatrix`: `treeMatrix par a` is the linking
  matrix of the plumbing graph `treeGraph par a` with these edges and weights.
* `Published2.Links.PlumbingTree.isTree_treeGraph`: that graph is a tree.
* `Published2.Links.PlumbingTree.exists_submatrix_eq_treeMatrix`: the linking matrix of every
  plumbing tree is such a matrix after a renumbering of the vertices.
-/

open Aarhus

namespace Published2.Links.PlumbingTree

variable {N : ℕ}

/-- The plumbing graph on the vertices `0, …, N` in which the vertex `j + 1` is joined to the
vertex `par j ≤ j`, with the weights `a`. -/
def treeGraph (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ) :
    Plumbing.Graph (N + 1) where
  graph := SimpleGraph.fromRel fun u v => ∃ j, j.succ = u ∧ parentOf par j = v
  weight := a

variable (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ)

/-- Two vertices are joined when one is the parent of the other. -/
theorem treeGraph_adj {u v : Fin (N + 1)} : (treeGraph par a).graph.Adj u v ↔
    ∃ j, (j.succ = u ∧ parentOf par j = v) ∨ (j.succ = v ∧ parentOf par j = u) := by
  rw [treeGraph, SimpleGraph.fromRel_adj, ← exists_or, and_iff_right_iff_imp]
  rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (parentOf_lt_succ par j).ne'
  · exact (parentOf_lt_succ par j).ne

/-- **The matrix of a framed tree is the linking matrix of a plumbing graph**: the graph in which
every vertex but the first is joined to its parent, with the framings as weights. -/
theorem treeMatrix_eq_linkingMatrix : treeMatrix par a = (treeGraph par a).linkingMatrix := by
  classical
  ext u v
  simp only [treeMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply, treeGraph_adj]
  rfl

/-- The edges of the graph are numbered by the vertices other than the first. -/
theorem bijective_edge : Function.Bijective fun j : Fin N =>
    (⟨s(j.succ, parentOf par j), (treeGraph_adj par a).2 ⟨j, Or.inl ⟨rfl, rfl⟩⟩⟩ :
      (treeGraph par a).graph.edgeSet) := by
  refine ⟨fun i j h => ?_, ?_⟩
  · rcases Sym2.eq_iff.1 (Subtype.ext_iff.1 h) with ⟨h, -⟩ | ⟨h₁, h₂⟩
    · exact Fin.succ_injective _ h
    · exact absurd (h₂ ▸ parentOf_lt_succ par i) (h₁ ▸ parentOf_lt_succ par j).not_gt
  · rintro ⟨e, he⟩
    induction e with
    | _ u v =>
      obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (treeGraph_adj par a).1 he
      · exact ⟨j, rfl⟩
      · exact ⟨j, Subtype.ext Sym2.eq_swap⟩

/-- The graph is a tree. -/
theorem isTree_treeGraph : (treeGraph par a).graph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card,
    ← Nat.card_congr (Equiv.ofBijective _ (bijective_edge par a)), Nat.card_fin, Nat.card_fin]
  refine ⟨SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨0, fun v => ?_⟩, rfl⟩
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
    · exact .rfl
    · exact (ih _ (parentOf_lt_succ par j)).trans
        ((treeGraph_adj par a).2 ⟨j, Or.inr ⟨rfl, rfl⟩⟩).reachable

/-- In a tree, the neighbour of `v` on the way to the root `r` is unique. -/
theorem eq_of_adj_of_dist_add_one {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {r v w w' : V}
    (hw : G.Adj w v) (hw' : G.Adj w' v) (h : G.dist r w + 1 = G.dist r v)
    (h' : G.dist r w' + 1 = G.dist r v) : w = w' := by
  obtain ⟨p, hp⟩ := (hG.connected r w).exists_walk_length_eq_dist
  obtain ⟨p', hp'⟩ := (hG.connected r w').exists_walk_length_eq_dist
  have e := (hG.existsUnique_path r v).unique
    ((p.concat hw).isPath_of_length_eq_dist (by rw [p.length_concat, hp, h]))
    ((p'.concat hw').isPath_of_length_eq_dist (by rw [p'.length_concat, hp', h']))
  simpa using congrArg SimpleGraph.Walk.penultimate e

/-- Every vertex `v` other than the root `r` has a neighbour that is closer to `r`. -/
theorem exists_adj_dist_lt {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {r v : V}
    (h : v ≠ r) : ∃ w, G.Adj w v ∧ G.dist r w < G.dist r v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact absurd rfl h
  | cons hw q =>
    refine ⟨_, hw.symm, ?_⟩
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := r), ← hp, SimpleGraph.Walk.length_cons]
    exact Nat.lt_succ_of_le (SimpleGraph.dist_le q)

/-- A tree has a numbering in which every vertex but the first is joined to exactly one earlier
vertex: order the vertices by their distance from a root. -/
theorem exists_numbering {G : SimpleGraph (Fin (N + 1))} (hG : G.IsTree) :
    ∃ (σ : Equiv.Perm (Fin (N + 1))) (par : (j : Fin N) → Fin (j.val + 1)), ∀ u v,
      G.Adj (σ u) (σ v) ↔
        ∃ j, (j.succ = u ∧ parentOf par j = v) ∨ (j.succ = v ∧ parentOf par j = u) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (N + 1)), ∀ i j, i ≤ j →
      G.dist 0 (σ i) ≤ G.dist 0 (σ j) := ⟨_, Tuple.monotone_sort (G.dist 0)⟩
  have h0 : σ 0 = 0 := by
    have h := hσ _ _ (Fin.zero_le (σ.symm 0))
    rw [Equiv.apply_symm_apply, SimpleGraph.dist_self, Nat.le_zero] at h
    exact (hG.connected.dist_eq_zero_iff.1 h).symm
  have hlt : ∀ i j, i < j → G.Adj (σ i) (σ j) → G.dist 0 (σ i) + 1 = G.dist 0 (σ j) := by
    intro i j hij h
    have := hσ i j hij.le
    rcases hG.dist_eq_dist_add_one_of_adj 0 h with h | h <;> omega
  -- the earlier neighbour of a vertex
  have hp : ∀ j : Fin N, ∃ i : Fin (j.val + 1),
      G.Adj (σ (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)) (σ j.succ) := by
    intro j
    obtain ⟨w, hw, hd⟩ := exists_adj_dist_lt hG.connected (r := 0) (v := σ j.succ) fun h =>
      Fin.succ_ne_zero j (σ.injective (h.trans h0.symm))
    have hlt : σ.symm w < j.succ := lt_of_not_ge fun h => by
      have := hσ _ _ h
      rw [Equiv.apply_symm_apply] at this
      exact this.not_gt hd
    refine ⟨⟨(σ.symm w).val, hlt⟩, ?_⟩
    exact (congrArg (G.Adj · (σ j.succ)) (σ.apply_symm_apply w)).mpr hw
  choose par hpar using hp
  refine ⟨σ, par, fun u v => ⟨fun h => ?_, ?_⟩⟩
  · wlog huv : v < u generalizing u v
    · have hne : u ≠ v := fun e => h.ne (congrArg σ e)
      obtain ⟨j, hj⟩ := this v u h.symm (hne.lt_of_le (not_lt.1 huv))
      exact ⟨j, hj.symm⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 ((Fin.zero_le v).trans_lt huv))
      refine ⟨j, Or.inl ⟨rfl, σ.injective ?_⟩⟩
      exact eq_of_adj_of_dist_add_one hG (hpar j) h.symm (hlt _ _ (parentOf_lt_succ par j) (hpar j))
        (hlt _ _ huv h.symm)
  · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hpar j).symm
    · exact hpar j

/-- **Every plumbing tree gives such a matrix**: for a plumbing graph that is a tree, the vertices
can be renumbered so that its linking matrix is the matrix of a tree given by parents, with the
weights of the vertices as framings. -/
theorem exists_submatrix_eq_treeMatrix (Γ : Plumbing.Graph (N + 1)) (hΓ : Γ.graph.IsTree) :
    ∃ (σ : Equiv.Perm (Fin (N + 1))) (par : (j : Fin N) → Fin (j.val + 1)),
      Γ.linkingMatrix.submatrix σ σ = treeMatrix par (Γ.weight ∘ σ) := by
  classical
  obtain ⟨σ, par, h⟩ := exists_numbering hΓ
  refine ⟨σ, par, Matrix.ext fun u v => ?_⟩
  simp only [treeMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply, Matrix.submatrix_apply, h,
    σ.apply_eq_iff_eq, Function.comp_apply]

end Published2.Links.PlumbingTree
