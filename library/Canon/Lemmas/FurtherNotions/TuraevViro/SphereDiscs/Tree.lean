import Canon.Lemmas.FurtherNotions.TuraevViro.SphereDiscs.Basic
import Canon.Lemmas.FurtherNotions.TuraevViro.SphereDiscs.ClosedWalk
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTransport
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSphere

/-!
# One ordinary 2-cell around a plane tree

In a decomposition of the sphere with discs that has one ordinary 2-cell and in which every disc
has one side, the walk around that 2-cell runs once around a plane tree: between the two passages of
an edge the walk is closed, so it passes every edge there twice or not at all.

## Main results

* `FurtherNotions.SphereDiscs.exists_treeShape`: the shape of the tree.
* `FurtherNotions.SphereDiscs.IsDiscSphere.exists_isTreeSphere`: the decomposition is a tree sphere.
-/

universe v u t

open CategoryTheory CombinatorialMapB StringNet

namespace ShortProofs.TuraevViroExtended.TreeShape

variable {ι : Type t} (s : ι → ι)

/-- The first darts of the edges stand in the word in their order. -/
theorem spikes_sublist : ∀ (T : TreeShape) (i : ι),
    (T.spikes s i).Sublist (List.iterate s i (T.len 0))
  | nil, _ => List.Sublist.refl _
  | leaf r, i => (spikes_sublist r (s i)).cons i
  | spike a r, i => by
    refine List.Sublist.cons_cons i ?_
    rw [a.len_eq_add, List.iterate_add, a.iterate_len s 0]
    exact (spikes_sublist a (s i)).append ((spikes_sublist r _).cons _)

/-- The two darts of an edge stand in the word one after the other. -/
theorem exists_lt_of_mem_spikes (flip : ι → ι) : ∀ (T : TreeShape) (i : ι), T.Paired s flip i →
    ∀ j ∈ T.spikes s i, ∃ p q, p < q ∧ q < T.len 0 ∧ s^[p] i = j ∧ s^[q] i = flip j
  | nil, _, _, _, hj => absurd hj List.not_mem_nil
  | leaf r, i, hT, j, hj => by
    obtain ⟨p, q, h1, h2, h3, h4⟩ := exists_lt_of_mem_spikes flip r (s i) hT j hj
    exact ⟨p + 1, q + 1, by omega, Nat.succ_lt_succ h2, h3, h4⟩
  | spike a r, i, ⟨ha, hr, he⟩, j, hj => by
    have hlen : (spike a r).len 0 = a.len 0 + (r.len 0 + 1) + 1 :=
      congrArg (· + 1) (a.len_eq_add _)
    have hlast : s^[a.len 0 + 1] i = a.last s (s i) := a.iterate_len s 0 (s i)
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨0, a.len 0 + 1, by omega, by omega, rfl, hlast.trans he⟩
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨p, q, h1, h2, h3, h4⟩ := exists_lt_of_mem_spikes flip a (s i) ha j hj
      exact ⟨p + 1, q + 1, by omega, by omega, h3, h4⟩
    · obtain ⟨p, q, h1, h2, h3, h4⟩ := exists_lt_of_mem_spikes flip r _ hr j hj
      have hs : ∀ n, s^[n + (a.len 0 + 2)] i = s^[n] (s (a.last s (s i))) := fun n => by
        rw [Function.iterate_add_apply, Function.iterate_succ_apply', hlast]
      exact ⟨p + (a.len 0 + 2), q + (a.len 0 + 2), by omega, by omega, (hs p).trans h3,
        (hs q).trans h4⟩

/-- Every dart of the word starts at the first vertex or at the far end of an edge, if the leaves
are loops. -/
theorem vert_eq_or_mem {α : Type*} (vert : ι → α) (flip : ι → ι)
    (hnext : ∀ x, vert (s x) = vert (flip x)) (hflip : ∀ x, flip (flip x) = x) :
    ∀ (T : TreeShape) (i : ι), T.Paired s flip i → (∀ x ∈ T.leaves s i, vert (flip x) = vert x) →
      ∀ x ∈ List.iterate s i (T.len 0),
        vert x = vert i ∨ vert x ∈ (T.spikes s i).map fun y => vert (flip y)
  | nil, _, _, _, _, hx => absurd hx List.not_mem_nil
  | leaf r, i, hT, hl, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl rfl
    have h := vert_eq_or_mem vert flip hnext hflip r (s i) hT
      (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx
    rwa [hnext, hl i List.mem_cons_self] at h
  | spike a r, i, ⟨ha, hr, he⟩, hl, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl rfl
    have hi : vert (flip i) ∈ ((spike a r).spikes s i).map fun y => vert (flip y) :=
      List.mem_map.2 ⟨i, List.mem_cons_self, rfl⟩
    rw [a.len_eq_add, List.iterate_add, a.iterate_len s 0] at hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases vert_eq_or_mem vert flip hnext hflip a (s i) ha
        (fun y hy => hl y (List.mem_append_left _ hy)) x hx with h | h
      · exact Or.inr (by rwa [h, hnext])
      · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
        exact Or.inr (List.mem_map.2 ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ hy), hyx⟩)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr (by rwa [show (a.last s (s i)) = flip i from he])
    · rcases vert_eq_or_mem vert flip hnext hflip r _ hr
        (fun y hy => hl y (List.mem_append_right _ hy)) x hx with h | h
      · exact Or.inl (by rw [h, hnext, he, hflip])
      · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
        exact Or.inr (List.mem_map.2 ⟨y, List.mem_cons_of_mem _ (List.mem_append_right _ hy), hyx⟩)

end ShortProofs.TuraevViroExtended.TreeShape

namespace FurtherNotions.SphereDiscs

open ShortProofs.TuraevViroExtended

variable {J : Type*} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {m : J → D}

/-- The walk around a 2-cell stays on it. -/
theorem face_iterate (M : CombinatorialMapB D V E F) (n : ℕ) (x : D) :
    M.face ((⇑(M.rot⁻¹ * M.flip))^[n] x) = M.face x :=
  ((M.face_eq_iff _ _).2 ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩).symm

/-- **The walk around a 2-cell is the word of a plane tree**, when behind its sides lies this 2-cell
again or else the side is a loop. -/
theorem exists_treeShape (hM : M.HasGenus 0) {f₀ : F} (hl : ∀ i, M.face i = f₀ →
      M.face (M.flip i) ≠ f₀ → M.vert (M.flip i) = M.vert i) (n : ℕ) : ∀ y : D, M.face y = f₀ →
    (List.iterate (⇑(M.rot⁻¹ * M.flip)) y n).Nodup →
    M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] y) = M.vert y →
      ∃ T : TreeShape, T.len 0 = n ∧ T.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip y ∧
        ∀ i, i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) y ↔
          i ∈ List.iterate (⇑(M.rot⁻¹ * M.flip)) y n ∧ M.face (M.flip i) ≠ f₀ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy hnd hv
  cases n with
  | zero => exact ⟨.nil, rfl, trivial, fun i => by simp [TreeShape.leaves, List.iterate]⟩
  | succ n =>
    have hs : M.vert ((M.rot⁻¹ * M.flip) y) = M.vert (M.flip y) := (vert_flip_eq_vert_next M y).symm
    have hface : M.face ((M.rot⁻¹ * M.flip) y) = f₀ := (face_iterate M 1 y).trans hy
    by_cases hf : M.face (M.flip y) = f₀
    swap
    · -- a loop
      obtain ⟨T, h1, h2, h3⟩ := ih n n.lt_succ_self _ hface (List.nodup_cons.1 hnd).2
        (by rw [hs, hl y hy hf]; exact hv)
      refine ⟨.leaf T, congrArg (· + 1) h1, h2, fun i => ?_⟩
      show i ∈ y :: _ ↔ i ∈ y :: _ ∧ _
      rw [List.mem_cons, List.mem_cons, h3]
      constructor
      · rintro (rfl | h)
        exacts [⟨Or.inl rfl, hf⟩, ⟨Or.inr h.1, h.2⟩]
      · rintro ⟨rfl | h, h'⟩
        exacts [Or.inl rfl, Or.inr ⟨h, h'⟩]
    -- an edge of the tree
    have hmem := M.flip_mem_of_isPath hM (γ := List.iterate (⇑(M.rot⁻¹ * M.flip)) y (n + 1))
      (by have := M.isPath_iterate (n + 1) y; rwa [hv] at this) hnd List.mem_cons_self
      (hy.trans hf.symm)
    obtain ⟨p, hp, hpy⟩ := List.mem_iterate.1 ((List.mem_cons.1 hmem).resolve_left (M.flip_ne y))
    replace hpy := hpy.symm
    obtain ⟨q, rfl⟩ : ∃ q, n = p + (q + 1) := ⟨n - p - 1, by omega⟩
    have hs' : M.vert ((M.rot⁻¹ * M.flip) (M.flip y)) = M.vert y :=
      (vert_flip_eq_vert_next M _).symm.trans (congrArg M.vert (M.flip_flip y))
    have hword : List.iterate (⇑(M.rot⁻¹ * M.flip)) y (p + (q + 1) + 1) =
        y :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) y) p ++ M.flip y ::
          List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip y)) q) := by
      show y :: List.iterate _ _ _ = _
      rw [List.iterate_add, hpy]
      rfl
    rw [hword] at hnd
    obtain ⟨-, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨hnd₁, hnd₂, -⟩ := List.nodup_append.1 hnd
    obtain ⟨a, a1, a2, a3⟩ := ih p (by omega) _ hface hnd₁ (by rw [hpy, hs])
    obtain ⟨r, r1, r2, r3⟩ := ih q (by omega) ((M.rot⁻¹ * M.flip) (M.flip y))
      ((face_iterate M 1 _).trans hf) (List.nodup_cons.1 hnd₂).2 (by
        rw [hs', ← hv, ← hpy, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
          ← Function.iterate_add_apply]
        congr 2
        omega)
    have hlast : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) y) = M.flip y := by
      rw [← hpy, ← a1]
      exact (a.iterate_len _ 0 _).symm
    refine ⟨.spike a r, ?_, ⟨a2, by rw [hlast]; exact r2, hlast⟩, fun i => ?_⟩
    · show a.len (r.len 0 + 1) + 1 = _
      rw [a.len_eq_add, a1, r1]
    · show i ∈ a.leaves _ _ ++ r.leaves _ _ ↔ _
      rw [hlast, List.mem_append, a3, r3, hword, List.mem_cons, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        exacts [⟨Or.inr (Or.inl h.1), h.2⟩, ⟨Or.inr (Or.inr (Or.inr h.1)), h.2⟩]
      · rintro ⟨rfl | h | rfl | h, h'⟩
        exacts [absurd hf h', Or.inl ⟨h, h'⟩, absurd (by rw [M.flip_flip, hy]) h', Or.inr ⟨h, h'⟩]

/-- **The far end of an edge is new**: the walk around a 2-cell has not been at the end of an edge
that it passes for the first time and will pass again. -/
theorem vert_ne_of_lt (hM : M.HasGenus 0) {x : D} {n p q t : ℕ}
    (hnd : (List.iterate (⇑(M.rot⁻¹ * M.flip)) x n).Nodup) (hpq : p < q) (hq : q < n) (ht : t ≤ p)
    (he : (⇑(M.rot⁻¹ * M.flip))^[q] x = M.flip ((⇑(M.rot⁻¹ * M.flip))^[p] x)) :
    M.vert ((⇑(M.rot⁻¹ * M.flip))^[t] x) ≠ M.vert (M.flip ((⇑(M.rot⁻¹ * M.flip))^[p] x)) := by
  intro hv
  obtain ⟨r, rfl⟩ : ∃ r, p = r + t := ⟨p - t, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = t + (r + 1 + l) := ⟨n - t - r - 1, by omega⟩
  have hpath := M.isPath_iterate (r + 1) ((⇑(M.rot⁻¹ * M.flip))^[t] x)
  rw [Function.iterate_succ_apply', ← vert_flip_eq_vert_next, ← Function.iterate_add_apply, ← hv]
    at hpath
  have hsub : (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((⇑(M.rot⁻¹ * M.flip))^[t] x) (r + 1)).Sublist
      (List.iterate (⇑(M.rot⁻¹ * M.flip)) x (t + (r + 1 + l))) := by
    rw [List.iterate_add _ _ t (r + 1 + l), List.iterate_add _ _ (r + 1) l]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  obtain ⟨k, hk, hk'⟩ := List.mem_iterate.1 (M.flip_mem_of_isPath hM hpath (hnd.sublist hsub)
    (List.mem_iterate.2 ⟨r, r.lt_succ_self, (Function.iterate_add_apply _ r t x)⟩)
    (by rw [← he, face_iterate, face_iterate]))
  rw [← he, ← Function.iterate_add_apply] at hk'
  have := (List.Nodup.getElem_inj_iff hnd (i := q) (j := k + t)
    (hi := by rw [List.length_iterate]; omega) (hj := by rw [List.length_iterate]; omega)).1
    (by simpa [List.getElem_iterate] using hk')
  omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A decomposition with one ordinary 2-cell in which every disc has one side is a tree
sphere**, and the leaves of the tree are the discs. -/
theorem IsDiscSphere.exists_isTreeSphere (h : IsDiscSphere M m)
    (hm : ∀ z j, M.face z = M.face (m j) → z = m j)
    (hf : ∀ z z', ¬ IsSide M m z → ¬ IsSide M m z' → M.face z = M.face z') {base : F → D}
    {Y : F → Option (Center C)} (hb : ∀ f, M.face (base f) = f)
    (hY : ∀ f, (∀ j, M.face (m j) ≠ f) → Y f = none) :
    ∃ (f₀ : F) (T : TreeShape), IsTreeSphere M base Y f₀ T ∧
      ∀ i, i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀) ↔ ∃ j, M.flip i = m j := by
  obtain ⟨z₀, hz₀⟩ : ∃ z, ¬ IsSide M m z := by
    obtain ⟨d⟩ := h.hasGenus.1
    by_cases hd : IsSide M m d
    exacts [⟨_, h.opposite d hd⟩, ⟨d, hd⟩]
  set f₀ := M.face z₀ with hf₀
  have hord : ∀ z, M.face z = f₀ ↔ ¬ IsSide M m z := fun z =>
    ⟨fun e ⟨j, hj⟩ => hz₀ ⟨j, e.symm.trans hj⟩, fun hz => hf z z₀ hz hz₀⟩
  have hside : ∀ i, M.face (M.flip i) ≠ f₀ ↔ ∃ j, M.flip i = m j := fun i => by
    rw [Ne, hord, not_not]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, hm _ j hj⟩, fun ⟨j, hj⟩ => ⟨j, by rw [hj]⟩⟩
  have hfix : ∀ j, (M.rot⁻¹ * M.flip) (m j) = m j := fun j => hm _ j (face_iterate M 1 (m j))
  have hl : ∀ i, M.face i = f₀ → M.face (M.flip i) ≠ f₀ → M.vert (M.flip i) = M.vert i :=
    fun i _ hi => by
      obtain ⟨j, hj⟩ := (hside i).1 hi
      rw [hj, ← hfix j, ← vert_flip_eq_vert_next, ← hj, M.flip_flip]
  obtain ⟨T, h1, h2, h3⟩ := exists_treeShape h.hasGenus hl
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f₀)) (base f₀) (hb f₀) (nodup_walk M _)
    (by rw [Function.iterate_minimalPeriod])
  have hleaf : ∀ i, i ∈ T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀) ↔ ∃ j, M.flip i = m j := by
    intro i
    rw [h3, hside]
    refine ⟨fun k => k.2, fun ⟨j, hj⟩ => ⟨(mem_walk_base_iff M hb f₀ i).2 ((hord i).2 ?_), j, hj⟩⟩
    rw [← M.flip_flip i, hj]
    exact h.opposite _ ⟨j, rfl⟩
  have hnd : (List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f₀) (T.len 0)).Nodup :=
    h1 ▸ nodup_walk M (base f₀)
  have hpq := T.exists_lt_of_mem_spikes (⇑(M.rot⁻¹ * M.flip)) M.flip (base f₀) h2
  refine ⟨f₀, T, ⟨hb, hY f₀ fun j e => hz₀ ⟨j, e.symm⟩, h1.symm, h2, fun i hi => ?_,
    fun f hne => ?_, ?_, fun p => ⟨fun hp e => ?_, fun hp => ?_⟩⟩, hleaf⟩
  · obtain ⟨j, hj⟩ := (hleaf i).1 hi
    rw [hj, hm _ j (hb _)]
    have : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (m j) = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 (hfix j)
    exact congrArg (List.iterate (⇑(M.rot⁻¹ * M.flip)) (m j)) this
  · obtain ⟨z, rfl⟩ := M.face_surjective f
    obtain ⟨j, hj⟩ := not_not.1 (mt (hord z).2 hne)
    exact ⟨M.flip (m j), (hleaf _).2 ⟨j, M.flip_flip _⟩, by rw [M.flip_flip, hj]⟩
  · refine List.Nodup.map_on (fun i hi i' hi' e => ?_) (hnd.sublist (T.spikes_sublist _ _))
    obtain ⟨p, q, hlt, hq, rfl, he⟩ := hpq i hi
    obtain ⟨p', q', hlt', hq', rfl, he'⟩ := hpq i' hi'
    rcases lt_trichotomy p p' with hp | rfl | hp
    · refine absurd ?_ (vert_ne_of_lt h.hasGenus hnd hlt' hq' (t := p + 1) hp he')
      rw [Function.iterate_succ_apply', ← vert_flip_eq_vert_next, e]
    · rfl
    · refine absurd ?_ (vert_ne_of_lt h.hasGenus hnd hlt hq (t := p' + 1) hp he)
      rw [Function.iterate_succ_apply', ← vert_flip_eq_vert_next, e]
  · obtain ⟨i, hi, hip⟩ := List.mem_map.1 hp
    obtain ⟨p', q, hlt, hq, rfl, he⟩ := hpq i hi
    exact vert_ne_of_lt h.hasGenus hnd hlt hq (t := 0) (Nat.zero_le _) he (e.symm.trans hip.symm)
  · obtain ⟨z, hz, rfl⟩ : ∃ z, M.face z = f₀ ∧ M.vert z = p := by
      obtain ⟨z, rfl⟩ := M.vert_surjective p
      by_cases hz : IsSide M m z
      · obtain ⟨j, hj⟩ := hz
        refine ⟨M.flip z, (hord _).2 (h.opposite z ⟨j, hj⟩), ?_⟩
        rw [vert_flip_eq_vert_next, hm z j hj, hfix]
      · exact ⟨z, (hord z).2 hz, rfl⟩
    exact (T.vert_eq_or_mem (⇑(M.rot⁻¹ * M.flip)) M.vert M.flip
      (fun x => (vert_flip_eq_vert_next M x).symm) M.flip_flip (base f₀) h2
      (fun i hi => hl i ((mem_walk_base_iff M hb f₀ i).1 ((h3 i).1 hi).1) ((h3 i).1 hi).2) z
      (h1 ▸ (mem_walk_base_iff M hb f₀ z).2 hz)).resolve_left hp

end FurtherNotions.SphereDiscs
