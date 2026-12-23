/-
Simple connectivity of complexes with a height.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus

/-!
# Complexes with a height

Let the vertices of a two-complex have heights, so that every edge changes the height by one, every
vertex but one has a lower neighbour, and two lower neighbours of a vertex have a common lower
neighbour with which they bound a two-cell.  Then the complex is simply connected.

## Main results

* `SimpleGraph.isSimplyConnectedWith_of_height`
-/

namespace SimpleGraph

open Walk

variable {V : Type*} {G : SimpleGraph V} {F : ∀ u, Set (G.Walk u u)} {r : V → ℕ} {o : V}

/-- A walk all of whose steps lower the height. -/
private def IsFalling (r : V → ℕ) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ d ∈ p.darts, r d.fst = r d.snd + 1

/-- A falling walk ends no higher than it began. -/
private theorem IsFalling.le {u v : V} {p : G.Walk u v} (hp : IsFalling r p) : r v ≤ r u := by
  induction p with
  | nil => exact le_rfl
  | cons h p ih =>
    simp only [IsFalling, darts_cons, List.forall_mem_cons] at hp
    have := ih hp.2
    omega

/-- From every vertex a walk falls to the lowest one. -/
private theorem exists_isFalling (hdown : ∀ s, s ≠ o → ∃ t, G.Adj s t ∧ r s = r t + 1) (s : V) :
    ∃ p : G.Walk s o, IsFalling r p := by
  induction hn : r s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : s = o
    · subst hs
      exact ⟨.nil, by simp [IsFalling]⟩
    · obtain ⟨t, ht, h⟩ := hdown s hs
      obtain ⟨p, hp⟩ := ih (r t) (by omega) t rfl
      exact ⟨.cons ht p, by simpa [IsFalling, h] using hp⟩

/-- Falling walks with the same ends are homotopic. -/
private theorem IsFalling.homotopic (hdown : ∀ s, s ≠ o → ∃ t, G.Adj s t ∧ r s = r t + 1)
    (hcell : ∀ {s t t'} (h : G.Adj s t) (h' : G.Adj s t'), r s = r t + 1 → r s = r t' + 1 → t ≠ t' →
      ∃ (u : V) (a : G.Adj t u) (a' : G.Adj u t'), r t = r u + 1 ∧
        Walk.cons h (.cons a (.cons a' (.cons h'.symm .nil))) ∈ F s)
    {s : V} {p q : G.Walk s o} (hp : IsFalling r p) (hq : IsFalling r q) : WalkHomotopic F p q := by
  induction hn : r s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases p with
    | nil =>
      cases q with
      | nil => exact .refl _
      | cons h q =>
        simp only [IsFalling, darts_cons, List.forall_mem_cons] at hq
        have := IsFalling.le hq.2
        omega
    | cons h p =>
      simp only [IsFalling, darts_cons, List.forall_mem_cons] at hp
      cases q with
      | nil =>
        have := IsFalling.le hp.2
        omega
      | cons h' q =>
        simp only [IsFalling, darts_cons, List.forall_mem_cons] at hq
        rename_i t t'
        by_cases ht : t = t'
        · subst ht
          exact (ih _ (by omega) hp.2 hq.2 rfl).cons h
        obtain ⟨u, a, a', hu, hc⟩ := hcell h h' hp.1 hq.1 ht
        obtain ⟨w, hw⟩ := exists_isFalling hdown u
        have h1 : WalkHomotopic F p (.cons a w) :=
          ih _ (by omega) hp.2 (by simpa [IsFalling, hu] using hw) rfl
        have h2 : WalkHomotopic F (.cons a'.symm w) q :=
          ih _ (by omega) (by simpa [IsFalling, show r t' = r u + 1 by omega] using hw) hq.2 rfl
        have h3 : WalkHomotopic F (Walk.cons h (.cons a .nil)) (.cons h' (.cons a'.symm .nil)) :=
          .of_append_reverse_nil (.of_mem hc)
        exact (h1.cons h).trans ((h3.append_right w).trans (h2.cons h'))

/-- **Complexes with a height.**  A complex is simply connected if every edge changes the height by
one, every vertex but one has a lower neighbour, and two lower neighbours of a vertex have a common
lower neighbour with which they bound a two-cell. -/
theorem isSimplyConnectedWith_of_height (r : V → ℕ) (o : V)
    (hr : ∀ {s t}, G.Adj s t → r s = r t + 1 ∨ r t = r s + 1)
    (hdown : ∀ s, s ≠ o → ∃ t, G.Adj s t ∧ r s = r t + 1)
    (hcell : ∀ {s t t'} (h : G.Adj s t) (h' : G.Adj s t'), r s = r t + 1 → r s = r t' + 1 → t ≠ t' →
      ∃ (u : V) (a : G.Adj t u) (a' : G.Adj u t'), r t = r u + 1 ∧
        Walk.cons h (.cons a (.cons a' (.cons h'.symm .nil))) ∈ F s) :
    G.IsSimplyConnectedWith F := by
  choose w hw using exists_isFalling hdown
  have key : ∀ {u v : V} (p : G.Walk u v), WalkHomotopic F (p.append (w v)) (w u) := by
    intro u v p
    induction p with
    | nil => exact .refl _
    | @cons u v x h p ih =>
      refine (ih.cons h).trans ?_
      rcases hr h with h1 | h1
      · exact IsFalling.homotopic hdown hcell (by simpa [IsFalling, h1] using hw v) (hw u)
      · have h2 : WalkHomotopic F (w v) (.cons h.symm (w u)) :=
          IsFalling.homotopic hdown hcell (hw v) (by simpa [IsFalling, h1] using hw u)
        exact (h2.cons h).trans (.backtrack .nil h (w u))
  refine ⟨connected_iff_exists_forall_reachable _ |>.2 ⟨o, fun v => ⟨(w v).reverse⟩⟩, fun u p => ?_⟩
  have h1 := (key p).append_right (w u).reverse
  rw [← Walk.append_assoc] at h1
  have h2 := WalkHomotopic.append_left p (.append_reverse_nil (F := F) (w u))
  rw [append_nil] at h2
  exact h2.symm.trans (h1.trans (.append_reverse_nil (w u)))

end SimpleGraph
