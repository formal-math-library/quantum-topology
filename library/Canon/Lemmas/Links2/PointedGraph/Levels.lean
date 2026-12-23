import Canon.PrincipalGraph.Dynkin
import Canon.Published2.PointedGraph.Depth

/-!
# Depths of a pointed graph from a table

A function on the vertices of a pointed graph is the depth when it vanishes at the base vertex,
changes by exactly one along every edge, and drops by one along some edge at every other vertex. A
graph with such a function is connected and bipartite.

## Main results

* `Published2.PointedGraph.IsLevel`: these conditions.
* `Published2.PointedGraph.IsLevel.depth_eq`: such a function is the depth.
-/

namespace Published2.PointedGraph

universe u

variable {V : Type u} {G : PointedGraph V}

/-- The base vertex has depth zero. -/
theorem depth_base (G : PointedGraph V) : depth G G.base = 0 :=
  SimpleGraph.edist_self

/-- The depths of the two ends of an edge differ by at most one. -/
theorem depth_le_depth_add_one {v w : V} (h : G.adj v w ≠ 0) : depth G w ≤ depth G v + 1 := by
  rcases eq_or_ne v w with rfl | hvw
  · exact le_self_add
  · refine SimpleGraph.edist_triangle.trans (add_le_add_right ?_ _)
    exact (SimpleGraph.edist_eq_one_iff_adj.2 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hvw, .inl h⟩)).le

/-- A vertex is even or odd when its depth is finite. -/
theorem mem_oddVertices_iff_notMem {v : V} (h : depth G v ≠ ⊤) :
    v ∈ oddVertices G ↔ v ∉ evenVertices G := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have key : ∀ m : ℕ, depth G v = m ↔ m = n := fun m => by
    rw [← hn, Nat.cast_inj, eq_comm]
  simp [oddVertices, evenVertices, key]

/-- In a connected graph depths are finite. -/
theorem depth_ne_top (hG : G.IsConnected) (v : V) : depth G v ≠ ⊤ :=
  SimpleGraph.edist_ne_top_iff_reachable.2 (hG.preconnected _ _)

/-- An edge of a connected graph whose ends have different depths joins an even to an odd vertex. -/
theorem mem_evenVertices_iff_mem_oddVertices (hG : G.IsConnected) {v w : V} (h : G.adj v w ≠ 0)
    (hvw : depth G v ≠ depth G w) : v ∈ evenVertices G ↔ w ∈ oddVertices G := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (depth_ne_top hG v)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (depth_ne_top hG w)
  have h1 := depth_le_depth_add_one h
  have h2 := depth_le_depth_add_one (v := w) (w := v) (by rwa [G.adj_comm])
  rw [← hm, ← hn] at h1 h2 hvw
  have h1' : n ≤ m + 1 := by exact_mod_cast h1
  have h2' : m ≤ n + 1 := by exact_mod_cast h2
  have h3' : m ≠ n := by exact_mod_cast hvw
  have h4 : v ∈ evenVertices G ↔ Even m := by
    simp only [evenVertices, Set.mem_ofPred_eq, ← hm, Nat.cast_inj, exists_eq_right']
  have h5 : w ∈ oddVertices G ↔ Odd n := by
    simp only [oddVertices, Set.mem_ofPred_eq, ← hn, Nat.cast_inj, exists_eq_right']
  rw [h4, h5]
  rcases (by omega : n = m + 1 ∨ m = n + 1) with rfl | rfl
  · exact ⟨Even.add_one, fun h => by simpa [Nat.even_add_one, Nat.odd_add_one] using h⟩
  · rw [Nat.even_add_one, Nat.not_even_iff_odd]

variable (G) in
/-- The function `l` on the vertices vanishes at the base vertex, changes by one along every edge,
and drops by one along some edge at every other vertex. -/
structure IsLevel (l : V → ℕ) : Prop where
  /-- The value at the base vertex. -/
  base : l G.base = 0
  /-- The change along an edge. -/
  adj : ∀ v w, G.adj v w ≠ 0 → l v = l w + 1 ∨ l w = l v + 1
  /-- Some edge leads one step towards the base vertex. -/
  down : ∀ v, v ≠ G.base → ∃ w, G.adj v w ≠ 0 ∧ l v = l w + 1

namespace IsLevel

variable {l : V → ℕ} (h : IsLevel G l)

include h

/-- Such a function is the depth. -/
theorem depth_eq (v : V) : depth G v = l v := by
  apply le_antisymm
  · induction hn : l v generalizing v with
    | zero =>
      have hv : v = G.base := by
        by_contra hne
        obtain ⟨w, -, hw⟩ := h.down v hne
        omega
      rw [hv, depth_base, Nat.cast_zero]
    | succ n ih =>
      obtain ⟨w, hw, hwv⟩ := h.down v (by rintro rfl; rw [h.base] at hn; omega)
      refine (depth_le_depth_add_one (by rwa [G.adj_comm])).trans ?_
      rw [Nat.cast_succ]
      exact add_le_add_left (ih w (by omega)) 1
  · refine le_iInf fun p => ?_
    have key : ∀ {a b : V} (p : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Walk a b),
        l b ≤ l a + p.length := by
      intro a b p
      induction p with
      | nil => simp
      | cons e p ih =>
        have h3 := ((SimpleGraph.fromRel_adj _ _ _).1 e).2
        rw [SimpleGraph.Walk.length_cons]
        have h4 := h.adj _ _ (h3.elim id fun h => by rwa [G.adj_comm])
        omega
    have := key p
    rw [h.base, zero_add] at this
    exact_mod_cast this

/-- A graph with such a function is connected. -/
theorem isConnected : G.IsConnected := by
  have key : ∀ v, (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Reachable G.base v := fun v =>
    SimpleGraph.edist_ne_top_iff_reachable.1 (by
      rw [← depth, h.depth_eq]
      exact ENat.natCast_ne_top _)
  exact { preconnected := fun v w => (key v).symm.trans (key w), nonempty := ⟨G.base⟩ }

/-- The two ends of an edge have different depths. -/
theorem depth_ne {v w : V} (hvw : G.adj v w ≠ 0) : depth G v ≠ depth G w := by
  rw [h.depth_eq, h.depth_eq, Ne, Nat.cast_inj]
  have := h.adj v w hvw
  omega

/-- The even vertices. -/
theorem mem_evenVertices (v : V) : v ∈ evenVertices G ↔ Even (l v) := by
  simp only [evenVertices, Set.mem_ofPred_eq, h.depth_eq, Nat.cast_inj, exists_eq_right']

/-- The odd vertices. -/
theorem mem_oddVertices (v : V) : v ∈ oddVertices G ↔ Odd (l v) := by
  simp only [oddVertices, Set.mem_ofPred_eq, h.depth_eq, Nat.cast_inj, exists_eq_right']

end IsLevel

end Published2.PointedGraph
