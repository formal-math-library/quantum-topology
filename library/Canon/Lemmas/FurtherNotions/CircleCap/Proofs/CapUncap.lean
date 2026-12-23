/-
Surfaces whose capped surface is given.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapMem

/-!
# Uncapping

A list with an outgoing circle is a surface if the first term of the capped list is one.

## Main results

* `FurtherNotions.CircleCap.isNodal_uncap`: two discs around the circle.
* `FurtherNotions.CircleCap.isNodal_uncap_unit`: one disc around the circle.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {α β X : OpenClosedBoundary L} {b : L}

/-- The brane before a slot is the last one before it in the word. -/
theorem labelBefore_of_word {l : CellList α β} (hn : l.slots.Nodup) {x : CellItem L _ _ _ _}
    (hx : x ∈ l) {a : ℕ × Option L} {A C : List (ℕ × Option L)} (hA : A ≠ [])
    (hw : x.word = A ++ a :: C) : l.labelBefore a.1 = lastBrane A := by
  obtain ⟨A, t, rfl⟩ := (List.eq_nil_or_concat' A).resolve_left hA
  rw [lastBrane_append_singleton]
  exact (IsTurn.labels (z := t) (z' := a) ⟨x, hx, by simp [hw], by simp [hw],
    A.map Prod.fst, C.map Prod.fst ++ x.word.map Prod.fst, by simp [hw]⟩ hn).1

/-- The brane before the first slot of a word is the last one. -/
theorem labelBefore_of_word_eq_cons {l : CellList α β} (hn : l.slots.Nodup)
    {x : CellItem L _ _ _ _} (hx : x ∈ l) {z : ℕ × Option L} {A : List (ℕ × Option L)}
    (hw : x.word = z :: A) : l.labelBefore z.1 = lastBrane (z :: A) := by
  rcases List.eq_nil_or_concat' A with rfl | ⟨A, t, rfl⟩
  · exact (IsTurn.labels (z := z) (z' := z) ⟨x, hx, by simp [hw], by simp [hw],
      [], [], by simp [hw]⟩ hn).1
  · rw [← List.cons_append, lastBrane_append_singleton]
    exact (IsTurn.labels (z := t) (z' := z) ⟨x, hx, by simp [hw], by simp [hw],
      z.1 :: A.map Prod.fst, A.map Prod.fst ++ [t.1], by simp [hw]⟩ hn).1

/-- The last brane of a word after a new slot. -/
theorem lastBrane_cons_cons (v : ℕ × Option L) (x : ℕ) (w : ℕ × Option L)
    (B : List (ℕ × Option L)) : lastBrane (v :: (x, w.2) :: B) = lastBrane (w :: B) := by
  rw [lastBrane_cons w, ← List.singleton_append, lastBrane_append (List.cons_ne_nil _ _),
    lastBrane_cons]

/-- **Criterion**: without incoming circles a list is a surface once each slot has one edge or
boundary, each boundary occurs once, every corner has a brane and the branes fit at the edges and
boundaries. -/
theorem isNodal_of_labels (hα : α.numClosed = 0) {l : CellList α β}
    (hn : l.slots.Nodup) (hends : (l.flatMap CellItem.ends).Perm l.slots)
    (hann : (l.filterMap annulusIndex).Perm (List.finRange β.numClosed))
    (hin : ((l.filterMap openInIndex).map Prod.fst).Perm (List.finRange α.numOpen))
    (hout : ((l.filterMap openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen))
    (hdisc : ∀ w, disc w ∈ l → w ≠ []) (hne : ∀ c w, annulus c w ∈ l → w ≠ [])
    (hsome : ∀ a ∈ l.slots, l.labelAfter a ≠ none)
    (hedge : ∀ a b, edge a b ∈ l →
      l.labelAfter a = l.labelBefore b ∧ l.labelAfter b = l.labelBefore a)
    (hi : ∀ o a, openIn o a ∈ l →
      l.labelBefore a = some (α.src o) ∧ l.labelAfter a = some (α.tgt o))
    (ho : ∀ o a, openOut o a ∈ l →
      l.labelBefore a = some (β.tgt o) ∧ l.labelAfter a = some (β.src o)) : l.IsNodal :=
  ⟨hn,
  hends,
  hann,
  by
    rw [List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
        ∀ c, c ∉ List.finRange α.numClosed),
      List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
        ∀ c, c ∉ (l.filterMap CellItem.closedInIndex).map Prod.fst)],
  hin,
  hout,
  hdisc,
  hne,
  hedge,
  hi,
  ho,
  fun c => (Fin.cast hα c).elim0,
  fun a ha h => absurd h (hsome a ha),
  fun a ha => by
    obtain ⟨c, -⟩ := mem_closedInSlots.1 ha
    exact (Fin.cast hα c).elim0⟩

/-- **Criterion**: a list with one outgoing circle is a surface if the branes are those of a surface
with one more interval. -/
theorem isNodal_annulus (hα : α.numClosed = 0) (hX : X.numClosed = 0) {W : List (ℕ × Option L)}
    {E post : CellList α (X.union (circleBoundary L))} {m : CellList α (X.union (capInterval b))}
    {v : ℕ} (hW : W ≠ []) (h : m.IsNodal)
    (hmem : ∀ z ∈ post, besideInterval X b z ∈ m) (hpost : ∀ z ∈ post, z.annulusIndex = none)
    (hin : m.filterMap openInIndex = (post.map (besideInterval X b)).filterMap openInIndex)
    (hout : m.filterMap openOutIndex =
      (capSlot X b, v) :: (post.map (besideInterval X b)).filterMap openOutIndex)
    (hE : ∀ z ∈ E, (∃ w, w ≠ [] ∧ z = disc w) ∨ ∃ a c, z = edge a c)
    {l : CellList α (X.union (circleBoundary L))} (hl : l = annulus (capCircle X) W :: (E ++ post))
    (hn : l.slots.Nodup) (hends : (l.flatMap CellItem.ends).Perm l.slots)
    (hsome : ∀ a ∈ l.slots, l.labelAfter a ≠ none)
    (hlab : ∀ z ∈ post, ∀ a ∈ z.ends,
      l.labelAfter a = m.labelAfter a ∧ l.labelBefore a = m.labelBefore a)
    (hedge : ∀ a c, edge a c ∈ E →
      l.labelAfter a = l.labelBefore c ∧ l.labelAfter c = l.labelBefore a) : l.IsNodal := by
  have hE₁ : E.filterMap annulusIndex = [] := List.filterMap_eq_nil_iff.2 fun z hz => by
    rcases hE z hz with ⟨w, -, rfl⟩ | ⟨a, c, rfl⟩ <;> rfl
  have hE₂ : E.filterMap openInIndex = [] := List.filterMap_eq_nil_iff.2 fun z hz => by
    rcases hE z hz with ⟨w, -, rfl⟩ | ⟨a, c, rfl⟩ <;> rfl
  have hE₃ : E.filterMap openOutIndex = [] := List.filterMap_eq_nil_iff.2 fun z hz => by
    rcases hE z hz with ⟨w, -, rfl⟩ | ⟨a, c, rfl⟩ <;> rfl
  have hl' {z : CellItem L _ _ _ _} (hz : z ∈ l) :
      z = annulus (capCircle X) W ∨ z ∈ E ∨ z ∈ post := by simpa [hl] using hz
  refine isNodal_of_labels hα hn hends ?_ ?_ ?_ ?_ ?_ hsome ?_ ?_ ?_
  · have h₁ : l.filterMap annulusIndex = [capCircle X] := by
      rw [hl, List.filterMap_cons, List.filterMap_append, hE₁, List.filterMap_eq_nil_iff.2 hpost]
      rfl
    rw [h₁]
    refine (List.perm_ext_iff_of_nodup (List.nodup_singleton _)
      (List.nodup_finRange _)).2 fun c => ?_
    have hc : c.val < X.numClosed + 1 := c.2
    simp only [List.mem_singleton, List.mem_finRange, iff_true]
    exact Fin.ext (by simp; omega)
  · have h₁ : l.filterMap openInIndex = m.filterMap openInIndex := by
      have h₂ : (post.map (besideInterval X b)).filterMap openInIndex =
          post.filterMap openInIndex := by
        rw [List.filterMap_map]
        exact List.filterMap_congr fun z _ => by
          cases z <;> first | rfl | (simp only [Function.comp_apply, besideInterval]; split <;> rfl)
      rw [hin, h₂, hl, List.filterMap_cons, List.filterMap_append, hE₂]
      rfl
    rw [h₁]
    exact h.openIn_perm
  · have h₁ : (m.filterMap openOutIndex).map Prod.fst = capSlot X b ::
        ((l.filterMap openOutIndex).map Prod.fst).map (Fin.castAdd 1) := by
      have h₂ : ((post.map (besideInterval X b)).filterMap openOutIndex).map Prod.fst =
          ((post.filterMap openOutIndex).map Prod.fst).map (Fin.castAdd 1) := by
        rw [List.filterMap_map, List.map_filterMap, List.map_filterMap, List.map_filterMap]
        exact List.filterMap_congr fun z _ => by
          cases z <;> first | rfl | (simp only [Function.comp_apply, besideInterval]; split <;> rfl)
      have h₃ : l.filterMap openOutIndex = post.filterMap openOutIndex := by
        rw [hl, List.filterMap_cons, List.filterMap_append, hE₃]
        rfl
      rw [hout, h₃]
      exact congrArg (capSlot X b :: ·) h₂
    have h₂ := h.openOut_perm
    rw [h₁] at h₂
    have h₃ := h₂.nodup_iff.2 (List.nodup_finRange _)
    rw [List.nodup_cons] at h₃
    refine (List.perm_ext_iff_of_nodup h₃.2.of_map (List.nodup_finRange _)).2 fun o => ?_
    simp only [List.mem_finRange, iff_true]
    have h₄ := h₂.mem_iff.2 (List.mem_finRange (Fin.castAdd 1 o))
    rcases List.mem_cons.1 h₄ with h₄ | h₄
    · have h₅ : o.val = X.numOpen := congrArg Fin.val h₄
      have h₆ : o.val < X.numOpen := o.2
      omega
    · obtain ⟨o', ho', e⟩ := List.mem_map.1 h₄
      exact Fin.castAdd_injective _ _ e ▸ ho'
  · intro w hw
    rcases hl' hw with hw | hw | hw
    · simp at hw
    · rcases hE _ hw with ⟨w', hw', e⟩ | ⟨a, c, e⟩
      · cases e
        exact hw'
      · cases e
    · exact h.disc_ne_nil w (hmem _ hw)
  · intro c w hw
    rcases hl' hw with hw | hw | hw
    · cases hw
      exact hW
    · rcases hE _ hw with ⟨w', hw', e⟩ | ⟨a, c, e⟩ <;> cases e
    · exact absurd (hpost _ hw) (by simp [annulusIndex])
  · intro a c hac
    rcases hl' hac with hac | hac | hac
    · simp at hac
    · exact hedge a c hac
    · obtain ⟨ha, ha'⟩ := hlab _ hac a (by simp [ends])
      obtain ⟨hc, hc'⟩ := hlab _ hac c (by simp [ends])
      rw [ha, ha', hc, hc']
      exact h.edge_labels a c (hmem _ hac)
  · intro o a hoa
    rcases hl' hoa with hoa | hoa | hoa
    · simp at hoa
    · rcases hE _ hoa with ⟨w', hw', e⟩ | ⟨a, c, e⟩ <;> cases e
    · obtain ⟨ha, ha'⟩ := hlab _ hoa a (by simp [ends])
      rw [ha, ha']
      exact h.openIn_labels o a (hmem _ hoa)
  · intro o a hoa
    rcases hl' hoa with hoa | hoa | hoa
    · simp at hoa
    · rcases hE _ hoa with ⟨w', hw', e⟩ | ⟨a, c, e⟩ <;> cases e
    · obtain ⟨ha, ha'⟩ := hlab _ hoa a (by simp [ends])
      rw [ha, ha']
      have := h.openOut_labels _ a (hmem _ hoa)
      have h₁ : (X.union (capInterval b)).src (Fin.castAdd 1 o) =
          (X.union (circleBoundary L)).src o :=
        (Fin.append_left _ _ (o : Fin X.numOpen)).trans
          (Fin.append_left _ _ (o : Fin X.numOpen)).symm
      have h₂ : (X.union (capInterval b)).tgt (Fin.castAdd 1 o) =
          (X.union (circleBoundary L)).tgt o :=
        (Fin.append_left _ _ (o : Fin X.numOpen)).trans
          (Fin.append_left _ _ (o : Fin X.numOpen)).symm
      rw [h₁, h₂] at this
      exact this

/-- The ends beside the interval. -/
theorem flatMap_ends_besideInterval (post : CellList α (X.union (circleBoundary L))) :
    (post.map (besideInterval X b)).flatMap CellItem.ends = post.flatMap CellItem.ends := by
  rw [List.flatMap_map]
  exact List.flatMap_congr fun z _ => by
    cases z <;> first | rfl | (rw [besideInterval]; split <;> rfl)

/-- The branes beside the slots that stay. -/
theorem labels_eq_beside {l post : CellList α (X.union (circleBoundary L))}
    {m : CellList α (X.union (capInterval b))} (hm : m.slots.Nodup) (hl : l.slots.Nodup)
    {v x y : ℕ} {w : ℕ × Option L} {B : List (ℕ × Option L)}
    (hD : disc ((v, some b) :: (x, w.2) :: (B ++ [(y, some b)])) ∈ m)
    (hA : annulus (capCircle X) (w :: B) ∈ l)
    (hpost : ∀ z ∈ post, z ∈ l ∧ besideInterval X b z ∈ m) {a : ℕ}
    (ha : a ∈ B.map Prod.fst ++ CellList.slots post) :
    l.labelAfter a = m.labelAfter a ∧ l.labelBefore a = m.labelBefore a := by
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem ht
    refine ⟨(labelAfter_eq hl hA (a := t.1) (v := t.2) (by simp [word])).trans
      (labelAfter_eq hm hD (a := t.1) (v := t.2) (by simp [word])).symm, ?_⟩
    rw [labelBefore_of_word hl hA (A := w :: B₁) (C := B₂) (by simp) rfl,
      labelBefore_of_word hm hD (A := (v, some b) :: (x, w.2) :: B₁) (C := B₂ ++ [(y, some b)])
        (by simp) (by simp [word]), lastBrane_cons_cons]
  · obtain ⟨z, hz, haz⟩ := mem_slots.1 ha
    have hw : z.word = word (besideInterval (α := α) X b z) := by
      cases z <;> first | rfl | (rw [besideInterval]; split <;> rfl)
    exact labels_eq_of_mem hm hl (hpost z hz).2 (hpost z hz).1 hw (hw ▸ haz)

/-- **Uncapping**, two discs around the circle. -/
theorem isNodal_uncap (hα : α.numClosed = 0) (hX : X.numClosed = 0) {v x y p q : ℕ}
    {w : ℕ × Option L} {B : List (ℕ × Option L)} {post : CellList α (X.union (circleBoundary L))}
    (hpost : ∀ z ∈ post, z.annulusIndex = none)
    (h : (capTerm X b v x y p q w [] B [] post).IsNodal) :
    CellList.IsNodal (annulus (capCircle X) (w :: B) :: post) := by
  obtain ⟨m, hm⟩ : ∃ m, m = capTerm X b v x y p q w [] B [] post := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : CellList α (X.union (circleBoundary L)),
    l = annulus (capCircle X) (w :: B) :: post := ⟨_, rfl⟩
  have hs : m.slots.Perm (v :: x :: y :: p :: q :: l.slots) := by
    simpa [hm, hl] using slots_capTerm (α := α) (X := X) (b := b) v x y p q w [] B [] post
  rw [← hm] at h
  rw [← hl]
  have hn : l.slots.Nodup := by
    have := hs.nodup_iff.1 h.nodup_slots
    simp only [List.nodup_cons] at this
    exact this.2.2.2.2.2
  have hmem : ∀ z ∈ post, besideInterval X b z ∈ m := fun z hz => by
    simp [hm, capTerm, List.mem_map_of_mem hz]
  have hA : annulus (capCircle X) (w :: B) ∈ l := by simp [hl]
  have hD : disc [w, (p, some b), (q, lastBrane (w :: B))] ∈ m := by simp [hm, capTerm]
  have hlab (a) (ha : a ∈ l.slots) :
      l.labelAfter a = m.labelAfter a ∧ l.labelBefore a = m.labelBefore a := by
    have ha' : a ∈ w.1 :: (B.map Prod.fst ++ CellList.slots post) := by
      simpa [hl, CellList.slots, word] using ha
    rcases List.mem_cons.1 ha' with rfl | ha'
    · refine ⟨(labelAfter_eq hn hA (a := w.1) (v := w.2) (by simp [word])).trans
        (labelAfter_eq h.nodup_slots hD (a := w.1) (v := w.2) (by simp [word])).symm, ?_⟩
      rw [labelBefore_of_word_eq_cons hn hA rfl, labelBefore_of_word_eq_cons h.nodup_slots hD rfl]
      rfl
    · exact labels_eq_beside (v := v) (x := x) (y := y) h.nodup_slots hn
        (by simp [hm, capTerm, lastBrane]) hA (fun z hz => ⟨by simp [hl, hz], hmem z hz⟩) ha'
  have hends : (post.flatMap CellItem.ends).Perm l.slots := by
    have h₁ := h.ends_perm.trans hs
    have h₂ : m.flatMap CellItem.ends = x :: p :: y :: q :: v :: post.flatMap CellItem.ends := by
      rw [← flatMap_ends_besideInterval (b := b)]
      simp [hm, capTerm, ends]
    rw [h₂] at h₁
    rw [List.perm_iff_count] at h₁ ⊢
    intro a
    have := h₁ a
    simp only [List.count_cons] at this
    omega
  exact isNodal_annulus (E := []) (v := v) hα hX (List.cons_ne_nil w B) h hmem hpost
    (by rw [hm]; rfl) (by rw [hm]; rfl) (by simp) hl hn (by simpa [hl, ends] using hends)
    (fun a ha => (hlab a ha).1 ▸ h.labelAfter_ne_none hα (hs.mem_iff.2 (by simp [ha])))
    (fun z hz a ha => hlab a (hends.mem_iff.1 (List.mem_flatMap.2 ⟨z, hz, ha⟩))) (by simp)

/-- **Uncapping**, one disc around the circle: the marked point has a unit. -/
theorem isNodal_uncap_unit (hα : α.numClosed = 0) (hX : X.numClosed = 0) {v x y w u : ℕ}
    {lx : Option L} {B : List (ℕ × Option L)} {post : CellList α (X.union (circleBoundary L))}
    (hpost : ∀ z ∈ post, z.annulusIndex = none) {m : CellList α (X.union (capInterval b))}
    (hm : m = disc ((v, some b) :: (x, lx) :: (B ++ [(y, some b)])) :: edge x y ::
      openOut (capSlot X b) v :: post.map (besideInterval X b)) (h : m.IsNodal)
    (hwu : (w :: u :: m.slots).Nodup) : CellList.IsNodal
      (annulus (capCircle X) ((w, lx) :: B) :: disc [(u, lx)] :: edge w u :: post) := by
  obtain ⟨l, hl⟩ : ∃ l : CellList α (X.union (circleBoundary L)),
    l = annulus (capCircle X) ((w, lx) :: B) :: disc [(u, lx)] :: edge w u :: post := ⟨_, rfl⟩
  rw [← hl]
  set S := B.map Prod.fst ++ CellList.slots post with hS
  have hs : m.slots.Perm (v :: x :: y :: S) := by
    have h₂ : m.slots = v :: x :: (B.map Prod.fst ++ y :: CellList.slots post) := by
      rw [hm, CellList.slots, CellList.slots, ← flatMap_word_besideInterval (b := b)]
      simp [word]
    rw [h₂]
    exact (List.perm_middle.cons _).cons _
  have hs' : l.slots.Perm (w :: u :: S) := by
    have h₂ : l.slots = w :: (B.map Prod.fst ++ u :: CellList.slots post) := by
      simp [hl, CellList.slots, word]
    rw [h₂]
    exact List.perm_middle.cons _
  have hn : l.slots.Nodup := by
    refine hs'.nodup_iff.2 (List.Nodup.sublist ?_ (((hs.cons u).cons w).nodup_iff.1 hwu))
    exact ((List.sublist_cons_of_sublist _ (List.sublist_cons_of_sublist _
      (List.sublist_cons_self _ _))).cons_cons _).cons_cons _
  have hmem : ∀ z ∈ post, besideInterval X b z ∈ m := fun z hz => by
    simp [hm, List.mem_map_of_mem hz]
  have hD : disc ((v, some b) :: (x, lx) :: (B ++ [(y, some b)])) ∈ m := by simp [hm]
  have hA : annulus (capCircle X) ((w, lx) :: B) ∈ l := by simp [hl]
  have hU : disc [(u, lx)] ∈ l := by simp [hl]
  have hlab (a) (ha : a ∈ S) :
      l.labelAfter a = m.labelAfter a ∧ l.labelBefore a = m.labelBefore a :=
    labels_eq_beside h.nodup_slots hn hD hA (fun z hz => ⟨by simp [hl, hz], hmem z hz⟩) ha
  have hends : (post.flatMap CellItem.ends).Perm S := by
    have h₁ := h.ends_perm.trans hs
    have h₂ : m.flatMap CellItem.ends = x :: y :: v :: post.flatMap CellItem.ends := by
      rw [← flatMap_ends_besideInterval (b := b)]
      simp [hm, ends]
    rw [h₂] at h₁
    rw [List.perm_iff_count] at h₁ ⊢
    intro a
    have := h₁ a
    simp only [List.count_cons] at this
    omega
  have hx : m.labelAfter x = lx := labelAfter_eq h.nodup_slots hD (by simp [word])
  have hlx : lastBrane ((w, lx) :: B) = lx := by
    have h₁ := (h.edge_labels x y (by simp [hm])).1
    rw [hx, labelBefore_of_word h.nodup_slots hD (A := (v, some b) :: (x, lx) :: B)
      (a := (y, some b)) (C := []) (by simp) (by simp [word]),
      lastBrane_cons_cons _ _ (w, lx)] at h₁
    exact h₁.symm
  have hw₁ : l.labelAfter w = lx := labelAfter_eq hn hA (by simp [word])
  have hu₁ : l.labelAfter u = lx := labelAfter_eq hn hU (by simp [word])
  have hw₂ : l.labelBefore w = lx := (labelBefore_of_word_eq_cons hn hA rfl).trans hlx
  have hu₂ : l.labelBefore u = lx := labelBefore_of_word_eq_cons hn hU (z := (u, lx)) (A := []) rfl
  refine isNodal_annulus (E := [disc [(u, lx)], edge w u]) (v := v) hα hX
    (List.cons_ne_nil (w, lx) B) h hmem hpost (by rw [hm]; rfl) (by rw [hm]; rfl) ?_ hl hn ?_ ?_
    (fun z hz a ha => hlab a (hends.mem_iff.1 (List.mem_flatMap.2 ⟨z, hz, ha⟩))) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact .inl ⟨_, by simp, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
  · have h₁ : l.flatMap CellItem.ends = w :: u :: post.flatMap CellItem.ends := by simp [hl, ends]
    rw [h₁]
    exact ((hends.cons u).cons w).trans hs'.symm
  · intro a ha
    have hx' : lx ≠ none := hx ▸ h.labelAfter_ne_none hα (hs.mem_iff.2 (by simp))
    rcases List.mem_cons.1 (hs'.mem_iff.1 ha) with rfl | ha
    · rwa [hw₁]
    rcases List.mem_cons.1 ha with rfl | ha
    · rwa [hu₁]
    · rw [(hlab a ha).1]
      exact h.labelAfter_ne_none hα (hs.mem_iff.2 (by simp [ha]))
  · intro a c hac
    obtain ⟨rfl, rfl⟩ : a = w ∧ c = u := by simpa using hac
    rw [hw₁, hw₂, hu₁, hu₂]
    exact ⟨rfl, rfl⟩

end FurtherNotions.CircleCap
