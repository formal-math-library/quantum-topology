import Canon.Lemmas.Links2.PointedGraph.Levels
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.StableSteps
import Canon.Published2.PointedGraph.Stable

/-!
# The test of a stable step

The enumeration of principal graphs in the proofs keeps, for every vertex of a depth, the row of its
numbers of edges to the vertices of the depth before.  A Boolean test on these rows decides whether
the graph is stable there.

## Main result

* `Published2.Links.SmallIndexSubfactors.isStableStep_iff`: the test decides the official stability.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph _root_.SmallIndexSubfactors.Enumeration

variable {V : Type*} {G : PointedGraph V} {n : ℕ}

/-- A vertex of positive depth has a neighbour in the depth before. -/
theorem exists_adj_of_depth {w : V} (hw : depth G w = n + 1) :
    ∃ v, depth G v = n ∧ G.adj v w ≠ 0 := by
  have htop : depth G w ≠ ⊤ := hw ▸ ENat.natCast_ne_top (n + 1)
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
  have hlen : p.reverse.length = n + 1 := by
    rw [p.length_reverse]
    exact_mod_cast hp.trans hw
  cases hr : p.reverse with
  | nil => simp [hr] at hlen
  | @cons _ v _ h q =>
    rw [hr, SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hlen
    have hadj : G.adj v w ≠ 0 := by
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
      · rwa [G.adj_comm]
      · exact h
    refine ⟨v, le_antisymm ?_ ?_, hadj⟩
    · exact hlen ▸ (SimpleGraph.edist_comm.trans_le q.edist_le)
    · have := hw ▸ depth_le_depth_add_one hadj
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 this

/-- A sum over a list in which at most one term is not zero. -/
theorem sum_map_eq {α : Type*} {l : List α} (hl : l.Nodup) {f : α → ℕ} {x : α} (hx : x ∈ l)
    (h : ∀ y ∈ l, f y ≠ 0 → y = x) : (l.map f).sum = f x := by
  classical
  rw [← List.sum_toFinset _ hl]
  exact Finset.sum_eq_single x
    (fun y hy hne => not_not.1 fun h0 => hne (h y (List.mem_toFinset.1 hy) h0))
    fun h => absurd (List.mem_toFinset.2 hx) h

/-- **The Boolean test is stability**: for the rows of numbers of edges from the vertices of depth
`n + 1` to those of depth `n`, each vertex being listed once, the test succeeds exactly when the
pointed graph is stable at depth `n`. -/
theorem isStableStep_iff {prev next : List V} (hp : prev.Nodup)
    (hpn : ∀ v, v ∈ prev ↔ depth G v = n) (hs : next.Nodup)
    (hsn : ∀ v, v ∈ next ↔ depth G v = n + 1) :
    isStableStep prev.length (next.map fun w => prev.map fun v => G.adj v w) = true ↔
      IsStableAt G n := by
  have hrow : ∀ i (hi : i < prev.length), ((next.map fun w => prev.map fun v => G.adj v w).map
      fun ρ => ρ.getD i 0).sum = (next.map fun w => G.adj prev[i] w).sum := fun i hi => by
    simp [hi, Function.comp_def]
  have key : isStableStep prev.length (next.map fun w => prev.map fun v => G.adj v w) = true ↔
      (∀ w ∈ next, (prev.map fun v => G.adj v w).sum = 1) ∧
        ∀ v ∈ prev, (next.map fun w => G.adj v w).sum ≤ 1 := by
    simp only [isStableStep, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range,
      Nat.ble_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h i hi => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      exact hrow i hi ▸ h i hi
    · exact (hrow i hi).trans_le (h _ (List.getElem_mem hi))
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v w w' hv hw hw' ha ha' => ?_, fun v v' w hv hv' hw ha ha' => ?_,
      fun v w hv hw => ?_⟩
    · exact (eq_of_sum_map_le_one hs (h2 v ((hpn v).2 hv)) ((hsn w).2 hw) ((hsn w').2 hw') ha ha').1
    · exact (eq_of_sum_map_le_one hp (h1 w ((hsn w).2 hw)).le ((hpn v).2 hv) ((hpn v').2 hv') ha
        ha').1
    · by_contra hlt
      have ha : G.adj v w ≠ 0 := by omega
      exact hlt (eq_of_sum_map_le_one hs (h2 v ((hpn v).2 hv)) ((hsn w).2 hw) ((hsn w).2 hw) ha
        ha).2.le
  · intro h
    refine ⟨fun w hw => ?_, fun v hv => ?_⟩
    · obtain ⟨v, hv, ha⟩ := exists_adj_of_depth ((hsn w).1 hw)
      rw [sum_map_eq hp ((hpn v).2 hv) fun y hy h0 =>
        h.not_merge y v w ((hpn y).1 hy) hv ((hsn w).1 hw) h0 ha]
      exact (h.adj_le_one v w hv ((hsn w).1 hw)).antisymm (Nat.one_le_iff_ne_zero.2 ha)
    · by_cases h0 : ∃ w ∈ next, G.adj v w ≠ 0
      · obtain ⟨w, hw, ha⟩ := h0
        rw [sum_map_eq hs hw fun y hy h0 =>
          h.not_split v y w ((hpn v).1 hv) ((hsn y).1 hy) ((hsn w).1 hw) h0 ha]
        exact h.adj_le_one v w ((hpn v).1 hv) ((hsn w).1 hw)
      · push Not at h0
        rw [List.sum_eq_zero]
        · exact zero_le_one
        · simpa using h0

end Published2.Links.SmallIndexSubfactors
