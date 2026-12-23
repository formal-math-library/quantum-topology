/-
Two paths joined by a column with two entries.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.GrowPair
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Paths

/-!
# Two paths joined by a column with two entries

If a column has unit entries in two ends of different paths and no other entry, then one of the
ends has square two; removing it leaves a smaller such pair.  So the two paths carry a pair of
strings grown from `([2], [2])`, use as many columns as they have rows, and are joined by a second
such column at their other ends.

## Main results

* `Knot.SliceRibbon.Lisca.IsConfig.exists_isGrown`: the two paths.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C P : Finset ℕ} {X Y : List ℕ} {g f : ℕ}

/-- The paths `X` and `Y` carry grown strings, live in the columns `P`, and are joined by `g` at
their first and by `f` at their last rows; every other column of `P` has three entries and meets
both. -/
structure IsGrown (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (g f : ℕ) (X Y : List ℕ) (P : Finset ℕ) :
    Prop where
  /-- The first list is a chain. -/
  chain_left : X.IsChain (Adj v R C)
  /-- The second list is a chain. -/
  chain_right : Y.IsChain (Adj v R C)
  /-- No row occurs twice. -/
  nodup : (X ++ Y).Nodup
  /-- The first list is closed. -/
  closed_left : Closed v R C X
  /-- The second list is closed. -/
  closed_right : Closed v R C Y
  /-- The lists consist of rows. -/
  mem_rows : ∀ x ∈ X ++ Y, x ∈ R
  /-- They use some of the columns. -/
  subset : P ⊆ C
  /-- As many columns as rows. -/
  card_eq : P.card = X.length + Y.length
  /-- The rows of the lists vanish outside these columns. -/
  zero_outside : ∀ x ∈ X ++ Y, ∀ k ∈ C, k ∉ P → v x k = 0
  /-- The other rows vanish on these columns. -/
  zero_rest : ∀ r ∈ R, r ∉ X ++ Y → ∀ k ∈ P, v r k = 0
  /-- The strings are grown. -/
  grow : GrowPair (wts v C X) (wts v C Y)
  /-- The first rows share a column of two entries. -/
  near : ∀ a ∈ X.head?, ∀ b ∈ Y.head?, IsPairCol v R C g a b
  /-- The last rows share a column of two entries. -/
  far : ∀ a ∈ X.getLast?, ∀ b ∈ Y.getLast?, IsPairCol v R C f a b
  /-- The first column is one of `P`. -/
  near_mem : g ∈ P
  /-- The second column is one of `P`. -/
  far_mem : f ∈ P
  /-- The two columns differ. -/
  ne : g ≠ f
  /-- The other columns have three entries and meet both paths. -/
  other : ∀ k ∈ P, k ≠ g → k ≠ f →
    (supp v R k).card = 3 ∧ (∃ x ∈ X, v x k ≠ 0) ∧ ∃ y ∈ Y, v y k ≠ 0

namespace IsGrown

/-- The two paths can be exchanged. -/
theorem symm (hG : IsGrown v R C g f X Y P) : IsGrown v R C g f Y X P where
  chain_left := hG.chain_right
  chain_right := hG.chain_left
  nodup := List.nodup_append_comm.1 hG.nodup
  closed_left := hG.closed_right
  closed_right := hG.closed_left
  mem_rows x hx := hG.mem_rows x (List.perm_append_comm.mem_iff.1 hx)
  subset := hG.subset
  card_eq := by rw [hG.card_eq, Nat.add_comm]
  zero_outside x hx := hG.zero_outside x (List.perm_append_comm.mem_iff.1 hx)
  zero_rest r hr hx := hG.zero_rest r hr fun h => hx (List.perm_append_comm.mem_iff.1 h)
  grow := hG.grow.symm
  near a ha b hb := (hG.near b hb a ha).symm
  far a ha b hb := (hG.far b hb a ha).symm
  near_mem := hG.near_mem
  far_mem := hG.far_mem
  ne := hG.ne
  other k hk h1 h2 := (hG.other k hk h1 h2).imp_right And.symm

/-- The two paths can be run through backwards. -/
theorem reverse (hG : IsGrown v R C g f X Y P) : IsGrown v R C f g X.reverse Y.reverse P where
  chain_left := List.isChain_reverse.2 (hG.chain_left.imp fun _ _ h => h.symm)
  chain_right := List.isChain_reverse.2 (hG.chain_right.imp fun _ _ h => h.symm)
  nodup := by
    have := hG.nodup
    simp only [List.nodup_append, List.nodup_reverse, List.mem_reverse] at this ⊢
    exact this
  closed_left x hx y ha := List.mem_reverse.2 (hG.closed_left x (List.mem_reverse.1 hx) y ha)
  closed_right x hx y ha := List.mem_reverse.2 (hG.closed_right x (List.mem_reverse.1 hx) y ha)
  mem_rows x hx := hG.mem_rows x (by simpa using hx)
  subset := hG.subset
  card_eq := by simpa using hG.card_eq
  zero_outside x hx := hG.zero_outside x (by simpa using hx)
  zero_rest r hr hx := hG.zero_rest r hr (by simpa using hx)
  grow := by simpa using hG.grow.reverse
  near a ha b hb := hG.far a (by simpa using ha) b (by simpa using hb)
  far a ha b hb := hG.near a (by simpa using ha) b (by simpa using hb)
  near_mem := hG.far_mem
  far_mem := hG.near_mem
  ne := hG.ne.symm
  other k hk h1 h2 :=
    (hG.other k hk h2 h1).imp_right fun hh =>
      ⟨by simpa using hh.1, by simpa using hh.2⟩

/-- The first path is not empty. -/
theorem left_ne_nil (hG : IsGrown v R C g f X Y P) : X ≠ [] := fun e =>
  hG.grow.ne_nil.1 (by simp [e])

/-- The second path is not empty. -/
theorem right_ne_nil (hG : IsGrown v R C g f X Y P) : Y ≠ [] := hG.symm.left_ne_nil

/-- The first row is an end. -/
theorem isEnd_head {x : ℕ} {l : List ℕ} (hG : IsGrown v R C g f (x :: l) Y P) :
    IsEnd v R C x := by
  have hx : x ∉ l := (List.nodup_cons.1 (List.nodup_append.1 hG.nodup).1).1
  refine isEnd_of_adj_unique (hG.mem_rows x (by simp)) fun a b ha hb => ?_
  have mem : ∀ z, Adj v R C x z → l.head? = some z := fun z hz => by
    refine hz.eq_head hG.chain_left hx ?_
    rcases List.mem_cons.1 (hG.closed_left x List.mem_cons_self z hz) with e | e
    · exact absurd e.symm hz.spec.2.2.1
    · exact e
  exact Option.some.inj ((mem a ha).symm.trans (mem b hb))

/-- The first rows of the two paths are on different paths. -/
theorem not_samePath {x y : ℕ} (hG : IsGrown v R C g f X Y P) (hx : x ∈ X) (hy : y ∈ Y) :
    ¬ SamePath v R C x y := fun hp =>
  List.disjoint_of_nodup_append hG.nodup (hG.closed_left.mem_of_samePath hp hx) hy

/-- The total excess of the two paths is `-2`. -/
theorem excess_add (hG : IsGrown v R C g f X Y P) :
    excess (wts v C X) + excess (wts v C Y) = -2 :=
  hG.grow.excess_add

end IsGrown

/-- The inductive step: the first end has square two. -/
private theorem exists_isGrown_step (h : IsConfig v R C) {u w : ℕ} (hp : IsPairCol v R C g u w)
    (hu : IsEnd v R C u) (hw : IsEnd v R C w) (hsep : ¬ SamePath v R C u w)
    (h2 : ip v C u u = 2)
    (ih : ∀ {j x : ℕ}, IsConfig v (R.erase u) (C.erase g) →
      IsPairCol v (R.erase u) (C.erase g) j x w → IsEnd v (R.erase u) (C.erase g) x →
      IsEnd v (R.erase u) (C.erase g) w → ¬ SamePath v (R.erase u) (C.erase g) x w →
      ∃ X Y f P, IsGrown v (R.erase u) (C.erase g) j f (x :: X) (w :: Y) P) :
    ∃ X Y f P, IsGrown v R C g f (u :: X) (w :: Y) P := by
  have hn : ¬ Adj v R C u w := fun ha => hsep ha.spec.2.2.2.2
  obtain ⟨j, hj, hjg, huj, hwj, hsum, h0, hnb, hzero⟩ := hp.exists_other h h2 hn
  rcases eq_or_lt_of_le (h.two_le w hp.right_mem) with hw2 | hw3
  · -- both rows have square two
    obtain ⟨j', -, -, -, -, -, h0', hnb', hzero'⟩ :=
      hp.symm.exists_other h hw2.symm fun ha => hn ha.symm
    obtain rfl : j' = j := by
      by_contra hne
      have := h0' j hj hjg (Ne.symm hne)
      simp [this] at hwj
    have hiso : ∀ r, ¬ Adj v R C u r := fun r hr => by
      obtain ⟨hrw, hm⟩ := hnb r hr
      have hnw : ¬ Adj v R C w r := fun ha => hsep (hr.spec.2.2.2.2.trans ha.spec.2.2.2.2.symm)
      rw [hzero' r hr.spec.2.1 hrw hr.spec.2.2.1.symm hnw, mul_zero] at hm
      norm_num at hm
    have hiso' : ∀ r, ¬ Adj v R C w r := fun r hr => by
      obtain ⟨hru, hm⟩ := hnb' r hr
      rw [hzero r hr.spec.2.1 hru hr.spec.2.2.1.symm (hiso r), mul_zero] at hm
      norm_num at hm
    have hpj : IsPairCol v R C j' u w := ⟨hj, hp.left_mem, hp.right_mem, hp.ne, huj, hwj,
      fun r hr h1 h3 => hzero r hr h1 h3 (hiso r)⟩
    refine ⟨[], [], j', {g, j'},
      { chain_left := List.isChain_singleton u
        chain_right := List.isChain_singleton w
        nodup := by simp [hp.ne]
        closed_left := fun x hx y ha => absurd (List.mem_singleton.1 hx ▸ ha) (hiso y)
        closed_right := fun x hx y ha => absurd (List.mem_singleton.1 hx ▸ ha) (hiso' y)
        mem_rows := by simp [hp.left_mem, hp.right_mem]
        subset := by simp [insert_subset_iff, hp.mem, hj]
        card_eq := by rw [card_pair hjg.symm]; rfl
        zero_outside := fun x hx k hk hkP => by
          simp only [mem_insert, mem_singleton, not_or] at hkP
          rcases List.mem_pair.1 hx with rfl | rfl
          · exact h0 k hk hkP.1 hkP.2
          · exact h0' k hk hkP.1 hkP.2
        zero_rest := fun r hr hx k hk => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false, not_or] at hx
          rcases (by simpa using hk : k = g ∨ k = j') with rfl | rfl
          · exact hp.eq_zero r hr hx.1 hx.2
          · exact hpj.eq_zero r hr hx.1 hx.2
        grow := by simpa [h2, hw2.symm] using GrowPair.base
        near := by rintro a ⟨⟩ b ⟨⟩; exact hp
        far := by rintro a ⟨⟩ b ⟨⟩; exact hpj
        near_mem := by simp
        far_mem := by simp
        ne := hjg.symm
        other := fun k hk h1 h3 => absurd hk (by simp [h1, h3]) }⟩
  -- the other row has square at least three
  have hg0 : ∀ r ∈ R.erase u, r ≠ w → v r g = 0 := fun r hr hrw =>
    hp.eq_zero r (mem_of_mem_erase hr) (mem_erase.1 hr).1 hrw
  have hprod : ∀ r ∈ R.erase u, ∀ s ∈ R.erase u, r ≠ s →
      ip v (C.erase g) r s = ip v C r s := fun r hr s hs hrs => by
    rw [ip_erase hp.mem]
    by_cases hrw : r = w
    · rw [hg0 s hs fun e => hrs (hrw.trans e.symm), mul_zero, sub_zero]
    · rw [hg0 r hr hrw, zero_mul, sub_zero]
  have hprod' := fun r hr s hs hrs => Or.inr (b := ip v (C.erase g) r s = ip v C r s)
    (a := ip v (C.erase g) r s = 0) (hprod r hr s hs hrs)
  have hwgt : ∀ r ∈ R.erase u, r ≠ w → ip v (C.erase g) r r = ip v C r r := fun r hr hrw => by
    rw [ip_erase hp.mem, hg0 r hr hrw, zero_mul, sub_zero]
  have hwgtw : ip v (C.erase g) w w = ip v C w w - 1 := by rw [ip_erase hp.mem, hp.right_sq]
  have hsub : R.erase u ⊆ R := erase_subset _ _
  have h' : IsConfig v (R.erase u) (C.erase g) := h.restrict hsub
    (by rw [card_erase_of_mem hp.left_mem, card_erase_of_mem hp.mem, h.card_eq])
    (fun r hr => by
      by_cases hrw : r = w
      · rw [hrw, hwgtw]; omega
      · rw [hwgt r hr hrw]; exact h.two_le r (mem_of_mem_erase hr)) hprod'
  have hwR' : w ∈ R.erase u := mem_erase.2 ⟨hp.ne.symm, hp.right_mem⟩
  obtain ⟨x, hux⟩ : ∃ x, Adj v R C u x := by
    by_contra hno
    push Not at hno
    have := (h'.col_single (k := j) (mem_erase.2 ⟨hjg, hj⟩) hwR' fun r hr hrw =>
      hzero r (mem_of_mem_erase hr) (mem_erase.1 hr).1 hrw (hno r)).2
      (hw.restrict hsub hprod' hwR')
    rw [hwgtw, sq, hwj] at this
    omega
  obtain ⟨hxw, hmx⟩ := hnb x hux
  have hxR' : x ∈ R.erase u := mem_erase.2 ⟨hux.spec.2.2.1.symm, hux.spec.2.1⟩
  have hxj : v x j * v x j = 1 := by
    calc v x j * v x j = (v u j * v u j) * (v x j * v x j) := by rw [huj, one_mul]
      _ = (v u j * v x j) * (v u j * v x j) := by ring
      _ = 1 := by rw [hmx]; ring
  have hj0 : ∀ r ∈ R, r ≠ u → r ≠ x → r ≠ w → v r j = 0 := fun r hr h1 h3 h4 =>
    hzero r hr h1 h4 fun ha => h3 (hu.adj_unique ha hux)
  have hpj : IsPairCol v (R.erase u) (C.erase g) j x w :=
    ⟨mem_erase.2 ⟨hjg, hj⟩, hxR', hwR', hxw, hxj, hwj,
      fun r hr h1 h3 => hj0 r (mem_of_mem_erase hr) (mem_erase.1 hr).1 h1 h3⟩
  have hxend : IsEnd v (R.erase u) (C.erase g) x := isEnd_of_adj_unique hxR' fun a b ha hb => by
    have hau : u ≠ a := (mem_erase.1 ha.spec.2.1).1.symm
    have hbu : u ≠ b := (mem_erase.1 hb.spec.2.1).1.symm
    rcases hux.symm.eq_or_eq (ha.of_restrict hsub hprod') (hb.of_restrict hsub hprod') hau with
      e | e
    · exact absurd e.symm hbu
    · exact e.symm
  obtain ⟨X, Y, f, P, hG⟩ := ih h' hpj hxend (hw.restrict hsub hprod' hwR')
    fun hs => hsep (hux.spec.2.2.2.2.trans (hs.of_restrict hsub hprod'))
  have hmem : ∀ z ∈ x :: X ++ w :: Y, z ∈ R.erase u := hG.mem_rows
  have huX : ∀ z ∈ x :: X ++ w :: Y, z ≠ u := fun z hz => (mem_erase.1 (hmem z hz)).1
  have hfC := mem_erase.1 (hG.subset hG.far_mem)
  have hadj : ∀ a b, Adj v R C a b → a ≠ u → b ≠ u → Adj v (R.erase u) (C.erase g) a b :=
    fun a b hab ha hb =>
      have ma := mem_erase.2 ⟨ha, hab.spec.1⟩
      have mb := mem_erase.2 ⟨hb, hab.spec.2.1⟩
      hab.restrict ma mb (hprod a ma b mb hab.spec.2.2.1)
  have hnd := List.nodup_append.1 hG.nodup
  have hwX : ∀ z ∈ x :: X, z ≠ w := fun z hz => hnd.2.2 z hz w List.mem_cons_self
  have hsupp : ∀ k, k ≠ g → k ∈ C → k ≠ j → supp v R k = supp v (R.erase u) k :=
    fun k h1 hk h3 => by
    ext r
    simp only [mem_supp, mem_erase]
    constructor
    · rintro ⟨hr, hne⟩
      exact ⟨⟨fun e => hne (e ▸ h0 k hk h1 h3), hr⟩, hne⟩
    · rintro ⟨⟨-, hr⟩, hne⟩
      exact ⟨hr, hne⟩
  refine ⟨x :: X, Y, f, insert g P,
    { chain_left := ?_
      chain_right := hG.chain_right.imp fun _ _ ha => ha.of_restrict hsub hprod'
      nodup := List.nodup_cons.2 ⟨fun hm => huX u hm rfl, hG.nodup⟩
      closed_left := ?_
      closed_right := ?_
      mem_rows := fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hp.left_mem)
        fun hz => mem_of_mem_erase (hmem z hz)
      subset := insert_subset hp.mem (hG.subset.trans (erase_subset _ _))
      card_eq := by
        rw [card_insert_of_notMem fun hm => (mem_erase.1 (hG.subset hm)).1 rfl, hG.card_eq]
        simp only [List.length_cons]
        omega
      zero_outside := ?_
      zero_rest := ?_
      grow := ?_
      near := by rintro a ⟨⟩ b ⟨⟩; exact hp
      far := ?_
      near_mem := mem_insert_self _ _
      far_mem := mem_insert_of_mem hG.far_mem
      ne := hfC.1.symm
      other := ?_ }⟩
  · exact List.isChain_cons.2 ⟨by rintro _ ⟨⟩; exact hux,
      hG.chain_left.imp fun _ _ ha => ha.of_restrict hsub hprod'⟩
  · intro z hz y ha
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [hu.adj_unique ha hux]; simp
    · by_cases hy : y = u
      · simp [hy]
      · exact List.mem_cons_of_mem _ (hG.closed_left z hz y
          (hadj z y ha (huX z (List.mem_append_left _ hz)) hy))
  · intro z hz y ha
    have hzu := huX z (List.mem_append_right _ hz)
    refine hG.closed_right z hz y (hadj z y ha hzu ?_)
    rintro rfl
    exact hnd.2.2 x List.mem_cons_self z hz (hu.adj_unique hux ha.symm)
  · intro z hz k hk hkP
    simp only [mem_insert, not_or] at hkP
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h0 k hk hkP.1 fun e => hkP.2 (e ▸ hG.near_mem)
    · exact hG.zero_outside z hz k (mem_erase.2 ⟨hkP.1, hk⟩) hkP.2
  · intro r hr hx k hk
    rw [List.cons_append, List.mem_cons, not_or] at hx
    rcases mem_insert.1 hk with rfl | hk
    · exact hp.eq_zero r hr hx.1 fun e => hx.2 (e ▸ List.mem_append_right _ List.mem_cons_self)
    · exact hG.zero_rest r (mem_erase.2 ⟨hx.1, hr⟩) hx.2 k hk
  · have eX : wts v (C.erase g) (x :: X) = wts v C (x :: X) := List.map_congr_left fun z hz =>
      hwgt z (hmem z (List.mem_append_left _ hz)) (hwX z hz)
    have eY : wts v (C.erase g) Y = wts v C Y := List.map_congr_left fun z hz =>
      hwgt z (hmem z (by simp [hz])) (ne_of_mem_of_not_mem hz (List.nodup_cons.1 hnd.2.1).1)
    have := hG.grow
    rw [eX, wts_cons w, eY, hwgtw] at this
    rw [wts_cons u, wts_cons w, h2]
    simpa using this.left
  · intro a ha b hb
    rw [List.getLast?_cons_cons] at ha
    have hpf := hG.far a ha b hb
    refine ⟨hfC.2, mem_of_mem_erase hpf.left_mem, mem_of_mem_erase hpf.right_mem, hpf.ne,
      hpf.left_sq, hpf.right_sq, fun r hr h1 h3 => ?_⟩
    by_cases hru : r = u
    · exact hru ▸ h0 f hfC.2 hfC.1 hG.ne.symm
    · exact hpf.eq_zero r (mem_erase.2 ⟨hru, hr⟩) h1 h3
  · intro k hk h1 h3
    have hkP := (mem_insert.1 hk).resolve_left h1
    by_cases hkj : k = j
    · subst hkj
      refine ⟨?_, ⟨u, List.mem_cons_self, fun e => by simp [e] at huj⟩,
        ⟨w, List.mem_cons_self, fun e => by simp [e] at hwj⟩⟩
      rw [show supp v R k = {u, x, w} by
        ext r
        simp only [mem_supp, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hr, hne⟩
          by_contra hc
          push Not at hc
          exact hne (hj0 r hr hc.1 hc.2.1 hc.2.2)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hp.left_mem, fun e => by simp [e] at huj⟩
          · exact ⟨hux.spec.2.1, fun e => by simp [e] at hxj⟩
          · exact ⟨hp.right_mem, fun e => by simp [e] at hwj⟩]
      rw [card_insert_of_notMem (by simp [hux.spec.2.2.1, hp.ne]), card_pair hxw]
    · obtain ⟨hc, ⟨a, ha, ha'⟩, hy⟩ := hG.other k hkP hkj h3
      exact ⟨by rw [hsupp k h1 (mem_of_mem_erase (hG.subset hkP)) hkj, hc],
        ⟨a, List.mem_cons_of_mem _ ha, ha'⟩, hy⟩

/-- **The pair lemma.**  A column with unit entries in two ends of different paths joins two
grown paths. -/
theorem IsConfig.exists_isGrown (h : IsConfig v R C) {u w : ℕ} (hp : IsPairCol v R C g u w)
    (hu : IsEnd v R C u) (hw : IsEnd v R C w) (hsep : ¬ SamePath v R C u w) :
    ∃ X Y f P, IsGrown v R C g f (u :: X) (w :: Y) P := by
  induction hn : R.card using Nat.strong_induction_on generalizing R C g u w with
  | _ n ih =>
    rcases h.col_pair hp.mem hu hw hp.ne hsep hp.eq_zero hp.left_sq hp.right_sq with h2 | h2
    · exact exists_isGrown_step h hp hu hw hsep h2 fun h' hp' hx hw' hs =>
        ih _ (hn ▸ card_erase_lt_of_mem hp.left_mem) h' hp' hx hw' hs rfl
    · obtain ⟨X, Y, f, P, hG⟩ := exists_isGrown_step h hp.symm hw hu (fun hs => hsep hs.symm) h2
        fun h' hp' hx hu' hs =>
          ih _ (hn ▸ card_erase_lt_of_mem hp.right_mem) h' hp' hx hu' hs rfl
      exact ⟨Y, X, f, P, hG.symm⟩

end Knot.SliceRibbon.Lisca
