import Canon.Lemmas.Subfactor.Gap.Level
import Canon.Published2.PointedGraph.InitialTriplePoint

/-!
# Initial triple points of weighted graphs

The proof of the index gap works with weighted graphs whose vertices carry a depth.  By the laws of
such a graph the depth is the distance from the base vertex, so the graph is a pointed graph in the
official sense, and its forks are the official initial triple points.

## Main results

* `Published2.Links.Subfactor.depth_toPointedGraph`: the two depths agree.
* `Published2.Links.Subfactor.exists_isFork_iff`: a graph forks after `n + 2` levels of one vertex
  exactly when it has an initial triple point at depth `n + 1`.
-/

open Set

namespace Published2.Links.Subfactor

open _root_.Subfactor.Gap

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- In a weighted graded graph the edges join vertices of neighbouring levels. -/
theorem depth_eq_of_adj_ne_zero (h : G.IsGraded d) {v w : V} (hvw : G.adj v w ≠ 0) :
    G.depth w = G.depth v + 1 ∨ G.depth v = G.depth w + 1 := by
  classical
  by_contra hn
  let u : Finset V := ((h.finite_depth (G.depth v + 1)).union
    (h.finite_depth (G.depth v - 1))).toFinset.erase w
  have hu : ∀ x, G.depth x = G.depth v + 1 ∨ G.depth v = G.depth x + 1 → x ∈ u := fun x hx => by
    refine Finset.mem_erase.2 ⟨fun e => hn (e ▸ hx), ?_⟩
    simp only [Finite.mem_toFinset, mem_union, mem_ofPred_eq]
    omega
  have h₁ := h.eigen v u hu
  have h₂ := h.eigen v (insert w u) fun x hx => Finset.mem_insert_of_mem (hu x hx)
  rw [Finset.sum_insert (Finset.notMem_erase _ _), h₁, add_eq_right, mul_eq_zero] at h₂
  exact h₂.elim (fun h0 => hvw (by exact_mod_cast h0)) (zero_lt_one.trans_le (h.one_le_wt w)).ne'

/-- A weighted graded graph without its weights and depths, as a pointed graph. -/
def toPointedGraph (h : G.IsGraded d) : PointedGraph V := ⟨G.adj, h.adj_comm, G.base⟩

/-- In a weighted graded graph the depth is the distance from the base vertex. -/
theorem depth_toPointedGraph (h : G.IsGraded d) (v : V) :
    PointedGraph.depth (toPointedGraph h) v = G.depth v := by
  refine le_antisymm ?_ (le_iInf fun p => ?_)
  · induction hn : G.depth v generalizing v with
    | zero =>
      rw [h.eq_base v hn]
      exact SimpleGraph.edist_self.le
    | succ n ih =>
      obtain ⟨u, hu, huv⟩ := h.exists_parent v (by omega)
      have hne : u ≠ v := by
        rintro rfl
        omega
      exact SimpleGraph.edist_triangle.trans (add_le_add (ih u (by omega))
        (SimpleGraph.edist_eq_one_iff_adj.2
          ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, .inl huv⟩)).le)
  · suffices ∀ {a b : V} (p : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Walk a b),
        G.depth b ≤ G.depth a + p.length from
      Nat.cast_le.2 ((this p).trans_eq ((congrArg (· + _) h.depth_base).trans (zero_add _)))
    intro a b p
    induction p with
    | nil => exact le_rfl
    | @cons a b c hab p ih =>
      have := hab.2.elim (depth_eq_of_adj_ne_zero h) fun h' => (depth_eq_of_adj_ne_zero h h').symm
      rw [SimpleGraph.Walk.length_cons]
      omega

/-- A weighted graded graph has a fork after `n + 2` levels of one vertex in the sense of the proofs
exactly when it has officially an initial triple point at depth `n + 1`. -/
theorem exists_isFork_iff (h : G.IsGraded d) (n : ℕ) :
    (∃ c P Q, G.IsFork n c P Q) ↔
      PointedGraph.HasInitialTriplePoint (toPointedGraph h) (n + 1) := by
  have h1 {k : ℕ} {v : V} : PointedGraph.depth (toPointedGraph h) v = k ↔ G.depth v = k := by
    rw [depth_toPointedGraph h, Nat.cast_inj]
  have h2 : {v | PointedGraph.depth (toPointedGraph h) v = (n + 1 : ℕ) + 1} =
      {v | G.depth v = n + 2} := ext fun v => h1 (k := n + 2)
  rw [PointedGraph.HasInitialTriplePoint, h2]
  constructor
  · rintro ⟨c, P, Q, hf⟩
    have h3 {v w : V} (hv : G.depth v ≤ n + 1) (hw : G.depth w = G.depth v + 1) :
        G.adj v w = 1 := by
      rw [(hf.chain.1 _ (Nat.lt_succ_of_le hv)).2 v rfl]
      rcases hv.eq_or_lt with hn | hn
      · rw [hn]
        rcases (hf.depth_iff w).1 (by omega) with rfl | rfl
        exacts [hf.adj_left, hf.adj_right]
      · rw [(hf.chain.1 (G.depth v + 1) (by omega)).2 w hw]
        exact hf.chain.2 _ (by omega)
    refine ⟨n.succ_pos, fun k hk => ?_, ?_, fun v hv => ?_⟩
    · have hc := hf.chain.1 k (Nat.lt_succ_of_le hk)
      exact ⟨c k, h1.2 hc.1, fun v hv => hc.2 v (h1.1 hv)⟩
    · rw [show {v | G.depth v = n + 2} = {P, Q} from ext hf.depth_iff, ncard_pair hf.ne]
    · rw [depth_toPointedGraph h, Nat.cast_le] at hv
      refine ⟨by_contra fun h0 => ?_, fun w => ?_⟩
      · have := depth_eq_of_adj_ne_zero h h0
        omega
      · by_cases h0 : G.adj v w = 0
        · exact h0.le.trans zero_le_one
        · rcases depth_eq_of_adj_ne_zero h h0 with hw | hw
          · exact (h3 hv hw).le
          · exact (h.adj_comm v w).trans_le (h3 (by omega) hw).le
  · rintro ⟨-, hu, hc, hs⟩
    have : Nonempty V := ⟨G.base⟩
    choose! c hc₁ hc₂ using hu
    obtain ⟨P, Q, hne, hPQ⟩ := ncard_eq_two.1 hc
    have h3 {k : ℕ} {v : V} (hk : k ≤ n + 1) (hv : G.depth v = k + 1) : G.adj (c k) v = 1 := by
      obtain ⟨u, hu, huv⟩ := h.exists_parent v (by omega)
      have hu' : PointedGraph.depth (toPointedGraph h) u = k := h1.2 (by omega)
      obtain rfl := hc₂ k hk u hu'
      exact le_antisymm ((hs _ (hu'.trans_le (Nat.cast_le.2 hk))).2 v)
        (Nat.one_le_iff_ne_zero.2 huv)
    have h4 (w : V) : G.depth w = n + 2 ↔ w = P ∨ w = Q := Set.ext_iff.1 hPQ w
    exact ⟨c, P, Q, ⟨fun k hk => ⟨h1.1 (hc₁ k (Nat.le_of_lt_succ hk)), fun v hv =>
      hc₂ k (Nat.le_of_lt_succ hk) v (h1.2 hv)⟩, fun k hk => h3 (by omega)
        (h1.1 (hc₁ _ (Nat.le_of_lt_succ hk)))⟩, hne, h4, h3 le_rfl ((h4 P).2 (.inl rfl)),
      h3 le_rfl ((h4 Q).2 (.inr rfl))⟩

end Published2.Links.Subfactor
