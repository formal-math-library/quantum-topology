import Canon.Lemmas.Links2.Proofs.Subfactor.InitialTriplePoint
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.Stability.Propagation
import Canon.Published2.PointedGraph.Stable

/-!
# Stability of a graph at a depth

The proofs call a graph with a depth function stable at a depth when it does not split, does not
merge and has no multiple edge there. On a pointed graph with its own depth this is the official
notion. The weighted graded graphs of the proofs are such pointed graphs.

## Main statements

* `Published2.Links.SmallIndexSubfactors.isStableAtDepth_iff`: numbers of edges and depths.
* `Published2.Links.SmallIndexSubfactors.isStableDepth_iff`: weighted graded graphs.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph Published2.Links.Subfactor _root_.Subfactor.Gap

variable {V : Type*}

/-- **Stability at a depth agrees**: a pointed graph is stable at a depth in the sense of the
proofs, for its numbers of edges and its depths, exactly when it is officially. -/
theorem isStableAtDepth_iff {G : PointedGraph V} {l : V → ℕ} (hl : ∀ v, depth G v = l v) {k : ℕ} :
    _root_.SmallIndexSubfactors.IsStableAtDepth G.adj l k ↔ IsStableAt G k := by
  have hk : ∀ {v} {n : ℕ}, depth G v = n ↔ l v = n := fun {v n} => by rw [hl, Nat.cast_inj]
  have hk' : ∀ {v}, depth G v = k + 1 ↔ l v = k + 1 := hk (n := k + 1)
  constructor
  · refine fun h => ⟨fun v w w' hv hw hw' h1 h2 => ?_, fun v v' w hv hv' hw h1 h2 => ?_,
      fun v w hv hw => ?_⟩
    · exact (h v v w w' (hk.1 hv) (hk.1 hv) (hk'.1 hw) (hk'.1 hw') h1 h2).1.1 rfl
    · exact (h v v' w w (hk.1 hv) (hk.1 hv') (hk'.1 hw) (hk'.1 hw) h1 h2).1.2 rfl
    · by_cases h0 : G.adj v w = 0
      · exact h0.le.trans zero_le_one
      · exact (h v v w w (hk.1 hv) (hk.1 hv) (hk'.1 hw) (hk'.1 hw) h0 h0).2.le
  · intro h v v' w w' hv hv' hw hw' h1 h2
    refine ⟨⟨?_, ?_⟩,
      (h.adj_le_one v w (hk.2 hv) (hk'.2 hw)).antisymm (Nat.one_le_iff_ne_zero.2 h1)⟩
    · rintro rfl
      exact h.not_split v w w' (hk.2 hv) (hk'.2 hw) (hk'.2 hw') h1 h2
    · rintro rfl
      exact h.not_merge v v' w (hk.2 hv) (hk.2 hv') (hk'.2 hw) h1 h2

/-- **Stability at a depth agrees** on the weighted graded graphs of the proofs, which are pointed
graphs with the same depths. -/
theorem isStableDepth_iff {G : WGraph V} {d : ℝ} (h : G.IsGraded d) {k : ℕ} :
    _root_.SmallIndexSubfactors.IsStableDepth G k ↔ IsStableAt (toPointedGraph h) k :=
  isStableAtDepth_iff (depth_toPointedGraph h)

end Published2.Links.SmallIndexSubfactors
