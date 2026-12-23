import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.LatticeConjectures.BranchingExistence

/-!
# Branchings that direct two edges in a given way

On a trivalent map two different edges can be directed at will: some branching gives each of them
the prescribed direction. For if at each end of the first edge the other two darts are paired, then
the direction of this edge does not matter for the condition on a branching, and a branching can be
reversed as a whole.

## Main results

* `FurtherTheorems.WalkerWang.exists_marking`: at each vertex a pair of neighbouring darts can be
  chosen, and the darts can be marked so that the two ends of each edge, and the two darts of each
  pair, have different marks.
* `FurtherTheorems.WalkerWang.exists_isBranching_of_edge_ne`: two different edges can be directed at
  will.
* `FurtherTheorems.WalkerWang.exists_branching_ne_of_edge_ne`: they can be directed towards given
  darts.
-/

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB LatticeConjectures

variable {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

/-- Let the dart `r v` and the next one be the pair of the vertex `v`, for every vertex of a
trivalent map. The darts have a marking in which the ends of each edge, and the darts of each pair,
have different marks. -/
theorem exists_marking (hΓ : Γ.IsTrivalent) (r : V → D) (hr : ∀ v, Γ.vert (r v) = v) :
    ∃ s : D → Bool, (∀ d, s (Γ.flip d) = !s d) ∧ ∀ v, s (Γ.rot (r v)) = !s (r v) := by
  classical
  have hvert := Γ.vert_rot_apply
  let p : D → D := fun d => if d = r (Γ.vert d) then Γ.rot d else
    if d = Γ.rot (r (Γ.vert d)) then r (Γ.vert d) else d
  have hp_r : ∀ v, p (r v) = Γ.rot (r v) := fun v => if_pos (congrArg r (hr v)).symm
  have hp_rot : ∀ v, p (Γ.rot (r v)) = r v := fun v => by
    simp [p, hvert, hr, (hΓ (r v)).2]
  have hp_else : ∀ d, d ≠ r (Γ.vert d) → d ≠ Γ.rot (r (Γ.vert d)) → p d = d := fun d h h' => by
    simp [p, h, h']
  let t : D × Bool → D × Bool := fun x => (p x.1, if p x.1 = x.1 then !x.2 else x.2)
  have ht : ∀ x, t (t x) = x := by
    rintro ⟨d, i⟩
    by_cases h : d = r (Γ.vert d)
    · obtain ⟨v, rfl⟩ : ∃ v, d = r v := ⟨_, h⟩
      simp [t, hp_r, hp_rot, (hΓ (r v)).2, (hΓ (r v)).2.symm]
    · by_cases h' : d = Γ.rot (r (Γ.vert d))
      · obtain ⟨v, rfl⟩ : ∃ v, d = Γ.rot (r v) := ⟨_, h'⟩
        simp [t, hp_r, hp_rot, (hΓ (r v)).2, (hΓ (r v)).2.symm]
      · simp [t, hp_else d h h']
  have ht' : ∀ x, t x ≠ x := fun ⟨d, i⟩ h => by
    simp only [t, Prod.mk.injEq] at h
    simp [h.1] at h
  let f : D × Bool → D × Bool := fun x => (Γ.flip x.1, x.2)
  have hf : ∀ x, f (f x) = x := fun x => by simp [f, Γ.flip_flip]
  have hf' : ∀ x, f x ≠ x := fun x h => Γ.flip_ne x.1 (congrArg Prod.fst h)
  obtain ⟨s, hsf, hst⟩ := exists_alternating_marking ⟨f, f, hf, hf⟩ ⟨t, t, ht, ht⟩ hf ht hf' ht'
  exact ⟨fun d => s (d, false), fun d => hsf (d, false), fun v => by
    simpa [t, hp_r, (hΓ (r v)).2] using hst (r v, false)⟩

/-- A marking of the darts as tails and heads, with different marks at the ends of each edge and
both marks at each vertex, is a branching. -/
theorem exists_isBranching_of_marking {s : D → Bool} (hs : ∀ d, s (Γ.flip d) = !s d)
    (h : ∀ v, ∃ d d', Γ.vert d = v ∧ Γ.vert d' = v ∧ s d' = !s d) :
    ∃ dir : E → D, Γ.IsBranching dir ∧ ∀ d, dir (Γ.edge d) = d ↔ s d = true := by
  let o : E → D := fun e => (Γ.edge_surjective e).choose
  have ho : ∀ e, Γ.edge (o e) = e := fun e => (Γ.edge_surjective e).choose_spec
  let dir : E → D := fun e => if s (o e) then o e else Γ.flip (o e)
  have hdir : ∀ d, dir (Γ.edge d) = d ↔ s d = true := by
    intro d
    rcases (Γ.edge_eq_iff _ _).1 (ho (Γ.edge d)) with h | h
    · simp only [dir, ← h]
      cases hb : s d <;> simp [Γ.flip_ne]
    · have hd : o (Γ.edge d) = Γ.flip d :=
        (Γ.flip_flip _).symm.trans (congrArg Γ.flip h.symm)
      simp only [dir, hd, hs, Γ.flip_flip]
      cases hb : s d <;> simp [Γ.flip_ne]
  refine ⟨dir, ⟨fun e => ?_, fun v => ?_⟩, hdir⟩
  · by_cases hb : s (o e)
    · simp [dir, hb, ho]
    · simp only [dir, hb, if_neg, Bool.false_eq_true, not_false_eq_true]
      exact ((Γ.edge_eq_iff _ _).2 (Or.inr (Γ.flip_flip _).symm)).trans (ho e)
  · obtain ⟨d, d', hd, hd', hdd⟩ := h v
    cases hb : s d
    · exact ⟨⟨d', hd', (hdir _).2 (by simp [hdd, hb])⟩, d, hd, fun h => by
        simp [(hdir _).1 h] at hb⟩
    · exact ⟨⟨d, hd, (hdir _).2 hb⟩, d', hd', fun h => by simp [(hdir _).1 h, hb] at hdd⟩

/-- At each vertex of a trivalent map two neighbouring darts can be chosen such that both are ends
of the edge of `a` or none is. -/
theorem exists_pair (hΓ : Γ.IsTrivalent) (a : D) (v : V) :
    ∃ d, Γ.vert d = v ∧ (Γ.edge d = Γ.edge a → Γ.rot d = Γ.flip d) ∧
      (Γ.edge d ≠ Γ.edge a → Γ.edge (Γ.rot d) ≠ Γ.edge a) := by
  have hvert := Γ.vert_rot_apply
  have hedge : ∀ d, Γ.edge d = Γ.edge a → d = a ∨ d = Γ.flip a := fun d h =>
    (Γ.edge_eq_iff a d).1 h.symm
  -- if only the end `x` of the edge lies at `v`, take the other two darts of `v`
  have hone : ∀ x, (∀ d, Γ.edge d = Γ.edge a → d = x ∨ d = Γ.flip x) → Γ.vert x = v →
      Γ.vert (Γ.flip x) ≠ v → ∃ d, Γ.vert d = v ∧ (Γ.edge d = Γ.edge a → Γ.rot d = Γ.flip d) ∧
        (Γ.edge d ≠ Γ.edge a → Γ.edge (Γ.rot d) ≠ Γ.edge a) := fun x hx hxv hxf =>
    ⟨Γ.rot x, (hvert x).trans hxv,
      fun h => (hx _ h).elim (fun h => ((hΓ x).2 h).elim) fun h =>
        (hxf (by rw [← h, hvert, hxv])).elim,
      fun _ h => (hx _ h).elim (fun h => hΓ.rot_rot_ne x h) fun h =>
        hxf (by rw [← h, hvert, hvert, hxv])⟩
  by_cases ha : Γ.vert a = v <;> by_cases hf : Γ.vert (Γ.flip a) = v
  · -- a loop at `v`
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hf.trans ha.symm) with h | h | h
    · exact (Γ.flip_ne a h).elim
    · exact ⟨a, ha, fun _ => h.symm, fun h => (h rfl).elim⟩
    · refine ⟨Γ.flip a, hf, fun _ => ?_, fun h' => (h' ?_).elim⟩
      · rw [Γ.flip_flip, h, (hΓ a).1]
      · exact Γ.edge_flip_apply a
  · exact hone a hedge ha hf
  · exact hone (Γ.flip a) (fun d h => by rw [Γ.flip_flip]; exact (hedge d h).symm) hf
      (by rwa [Γ.flip_flip])
  · obtain ⟨d, rfl⟩ := Γ.vert_surjective v
    exact ⟨d, rfl, fun h => (hedge d h).elim (fun h => (ha (by rw [h])).elim) fun h =>
      (hf (by rw [h])).elim, fun _ h => (hedge _ h).elim (fun h => ha (by rw [← h, hvert]))
        fun h => hf (by rw [← h, hvert])⟩

/-- The direction of two different edges of a trivalent map can be prescribed: for two darts of
different edges some branching directs both edges from these darts on. -/
theorem exists_isBranching_of_edge_ne (hΓ : Γ.IsTrivalent) {a c : D} (h : Γ.edge a ≠ Γ.edge c) :
    ∃ dir : E → D, Γ.IsBranching dir ∧ dir (Γ.edge a) = a ∧ dir (Γ.edge c) = c := by
  classical
  choose r hr hr1 hr2 using exists_pair hΓ a
  obtain ⟨s, hs, hs'⟩ := exists_marking hΓ r hr
  have hflip := Γ.edge_flip_apply
  let s' : D → Bool := fun d => if Γ.edge d = Γ.edge a then decide (d = a) else (s d == s c)
  have h1 : ∀ d, s' (Γ.flip d) = !s' d := fun d => by
    by_cases hd : Γ.edge d = Γ.edge a
    · rcases (Γ.edge_eq_iff a d).1 hd.symm with rfl | rfl
      · simp [s', hflip, Γ.flip_ne]
      · simp [s', hflip, Γ.flip_ne, Γ.flip_flip]
    · simp only [s', hflip, hd, if_false, hs]
      cases s d <;> cases s c <;> rfl
  obtain ⟨dir, hdir, hiff⟩ := exists_isBranching_of_marking h1 fun v =>
    ⟨r v, Γ.rot (r v), hr v, (Γ.vert_rot_apply _).trans (hr v), by
      by_cases hd : Γ.edge (r v) = Γ.edge a
      · rw [hr1 v hd, h1]
      · simp only [s', hd, hr2 v hd, if_false, hs']
        cases s (r v) <;> cases s c <;> rfl⟩
  exact ⟨dir, hdir, (hiff a).2 (by simp [s']), (hiff c).2 (by simp [s', h.symm])⟩

/-- Two different edges of a trivalent map can be directed towards given darts of them. -/
theorem exists_branching_ne_of_edge_ne (hΓ : Γ.IsTrivalent) {d d' : D}
    (h : Γ.edge d ≠ Γ.edge d') :
    ∃ b : {dir : E → D // Γ.IsBranching dir}, b.1 (Γ.edge d) ≠ d ∧ b.1 (Γ.edge d') ≠ d' := by
  rw [← Γ.edge_flip_apply, ← Γ.edge_flip_apply d'] at h
  obtain ⟨dir, h1, h2, h3⟩ := exists_isBranching_of_edge_ne hΓ h
  rw [Γ.edge_flip_apply] at h2 h3
  exact ⟨⟨dir, h1⟩, fun h => Γ.flip_ne _ (h2.symm.trans h),
    fun h => Γ.flip_ne _ (h3.symm.trans h)⟩

end FurtherTheorems.WalkerWang
