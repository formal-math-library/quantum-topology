/-
Surfaces with intervals in place of incoming circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Entries
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles.Items

/-!
# Intervals in place of incoming circles: surfaces

Let `γ` have an interval from `b` to `b` in place of each circle of `α`.  The surfaces that start at
`α` correspond to those that start at `γ` whose new intervals are alone on their boundary circles.

## Main definitions

* `FurtherNotions.CircleCap.openCircles`: a surface with intervals in place of incoming circles.
* `FurtherNotions.CircleCap.closeCircles`: a surface with incoming circles in place of some intervals.

## Main results

* `FurtherNotions.CircleCap.isNodal_openCircles`, `FurtherNotions.CircleCap.hasEntries_openCircles`,
  `FurtherNotions.CircleCap.isNodal_closeCircles`: these are surfaces of the two kinds.
* `FurtherNotions.CircleCap.closeCircles_openCircles`, `FurtherNotions.CircleCap.openCircles_closeCircles`:
  the two are inverse to each other.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem Equiv Perm List MulAction
open scoped Pointwise

section Perm

variable {f g : Perm ℕ} {S : Set ℕ} {x y s : ℕ}

/-- A finite set that a permutation maps into itself contains the cycles of its points. -/
theorem mem_of_sameCycle (hS : S.Finite) (h : ∀ x ∈ S, f x ∈ S) (hxy : f.SameCycle x y)
    (hx : x ∈ S) : y ∈ S :=
  (mem_iff_of_sameCycle ((mem_stabilizer_set_iff_smul_set_subset hS).2 (by
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz)) hxy).1 hx

/-- The boundaries on the boundary circle of the boundary `s`. -/
theorem mem_rim_iff_of_opposite (hs : g s = s) (hx : g x = x) :
    x ∈ rim f g s ↔ (g * f).SameCycle s x := by
  have h (y : ℕ) (hy : g y = y) : g⁻¹ y = y := Perm.inv_eq_iff_eq.2 hy.symm
  rw [← mul_inv_cancel_right (g * f) g, mul_assoc g, sameCycle_conj, h s hs, h x hx]
  rfl

end Perm

variable {L : Type u} {α β γ : OpenClosedBoundary L}

section Labels

variable {l : CellList α β} {a s : ℕ} (hl : l.IsNodal)

include hl

/-- On an incoming circle there are no branes. -/
theorem labelAfter_of_closedIn {c : Fin α.numClosed} (hc : closedIn c s ∈ l)
    (h : l.faceStep.SameCycle s a) : a ∈ l.slots ∧ l.labelAfter a = none :=
  mem_of_sameCycle (S := {x | x ∈ l.slots ∧ l.labelAfter x = none})
    (l.slots.finite_toSet.subset fun _ hx => hx.1)
    (fun _ hx => (hl.faceStep_mem_of_labelAfter_eq_none hx.1 hx.2).1) h
    ⟨hl.end_mem_slots hc (by simp [ends]), (hl.closedIn_labels c s hc).2⟩

/-- The corners without a brane are those on the incoming circles. -/
theorem labelAfter_eq_none_iff (ha : a ∈ l.slots) :
    l.labelAfter a = none ↔ ∃ s ∈ l.closedInSlots, l.faceStep.SameCycle a s := by
  refine ⟨hl.closed_face a ha, fun ⟨s, hs, h⟩ => ?_⟩
  obtain ⟨c, hc⟩ := CellList.mem_closedInSlots.1 hs
  exact (labelAfter_of_closedIn hl hc h.symm).2

/-- Across an edge the branes agree. -/
theorem labelAfter_opposite (ha : a ∈ l.slots) (h : l.opposite a ≠ a) :
    l.opposite a ∈ l.slots ∧ l.labelAfter (l.opposite a) = l.labelBefore a := by
  obtain ⟨x, hx, hax⟩ := hl.exists_end ha
  cases x with
  | edge p q =>
    obtain ⟨hp, hq⟩ := hl.opposite_edge hx
    obtain ⟨h₁, h₂⟩ := hl.edge_labels p q hx
    obtain rfl | rfl := mem_pair.1 hax
    · exact ⟨hp.symm ▸ hl.end_mem_slots hx (by simp [ends]), hp.symm ▸ h₂⟩
    · exact ⟨hq.symm ▸ hl.end_mem_slots hx (by simp [ends]), hq.symm ▸ h₁⟩
  | closedIn c s | openIn c s | openOut c s =>
    obtain rfl := mem_singleton.1 hax
    exact absurd (hl.opposite_eq_self hx rfl) h
  | _ => simp [ends] at hax

end Labels

variable (b : L) (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen)

/-- A surface with the brane `b` on the incoming circles, which become intervals. -/
def openCircles (l : CellList α β) : CellList γ β := l.map (openItem b e)

section Open

variable (l : CellList α β) {a s : ℕ}

/-- The slots with their branes. -/
theorem flatMap_word_openCircles : (openCircles b e l).flatMap CellItem.word =
    (l.flatMap CellItem.word).map (fillCorner b) := by
  simp [openCircles, flatMap_map, map_flatMap, word_openItem]

/-- The slots. -/
theorem slots_openCircles : (openCircles b e l).slots = l.slots := by
  rw [CellList.slots, flatMap_word_openCircles, map_map]
  rfl

/-- The slots of edges and boundaries. -/
theorem flatMap_ends_openCircles : (openCircles b e l).flatMap ends = l.flatMap ends := by
  simp only [openCircles, flatMap_map, ends_openItem]

/-- The outgoing circles. -/
theorem filterMap_annulusIndex_openCircles :
    (openCircles b e l).filterMap annulusIndex = l.filterMap annulusIndex :=
  filterMap_map.trans (filterMap_congr fun x _ => by cases x <;> rfl)

/-- The outgoing intervals. -/
theorem filterMap_openOutIndex_openCircles :
    (openCircles b e l).filterMap openOutIndex = l.filterMap openOutIndex :=
  filterMap_map.trans (filterMap_congr fun x _ => by cases x <;> rfl)

/-- The next slots. -/
theorem next_openCircles : (openCircles b e l).next = l.next := by
  simp only [CellList.next_eq, openCircles, map_map]
  exact congrArg prod (map_congr_left fun x _ => by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, word_openItem, map_map]
    rfl)

/-- The opposite slots. -/
theorem opposite_openCircles : (openCircles b e l).opposite = l.opposite := by
  simp [CellList.opposite_eq, openCircles, Function.comp_def, ends_openItem]

/-- The steps along the boundary circles. -/
theorem faceStep_openCircles : (openCircles b e l).faceStep = l.faceStep := by
  rw [CellList.faceStep, next_openCircles, opposite_openCircles, CellList.faceStep]

variable {b e l}

/-- The brane after a slot. -/
theorem labelAfter_openCircles (hn : l.slots.Nodup) (ha : a ∈ l.slots) :
    (openCircles b e l).labelAfter a = some ((l.labelAfter a).getD b) := by
  obtain ⟨⟨a, v⟩, h, rfl⟩ := mem_map.1 ha
  obtain ⟨x, hx, h⟩ := mem_flatMap.1 h
  rw [CellList.labelAfter_eq hn hx h]
  exact CellList.labelAfter_eq ((slots_openCircles b e l).symm ▸ hn) (mem_map_of_mem hx)
    ((word_openItem b e x).symm ▸ mem_map_of_mem h)

/-- The brane before a slot. -/
theorem labelBefore_openCircles (hn : l.slots.Nodup) (ha : a ∈ l.slots) :
    (openCircles b e l).labelBefore a = some ((l.labelBefore a).getD b) := by
  rw [CellList.labelBefore, next_openCircles,
    labelAfter_openCircles hn (CellList.next_symm_mem_of_nodup ha), CellList.labelBefore]

/-- The edges. -/
theorem edge_mem_openCircles {p q : ℕ} : edge p q ∈ openCircles b e l ↔ edge p q ∈ l := by
  refine mem_map.trans ⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  cases x <;> simp_all [openItem]

/-- The outgoing intervals. -/
theorem openOut_mem_openCircles {o : Fin β.numOpen} :
    openOut o a ∈ openCircles b e l ↔ openOut o a ∈ l := by
  refine mem_map.trans ⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  cases x <;> simp_all [openItem]

/-- The new intervals were incoming circles. -/
theorem openIn_inl_mem_openCircles {c : Fin α.numClosed} :
    openIn (e (.inl c)) a ∈ openCircles b e l ↔ closedIn c a ∈ l := by
  refine mem_map.trans ⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  cases x <;> simp_all [openItem]

/-- The old incoming intervals. -/
theorem openIn_inr_mem_openCircles {o : Fin α.numOpen} :
    openIn (e (.inr o)) a ∈ openCircles b e l ↔ openIn o a ∈ l := by
  refine mem_map.trans ⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  cases x <;> simp_all [openItem]

/-- Each interval of `γ` occurs once if and only if each boundary of `α` does. -/
theorem perm_openIn_openCircles :
    (((openCircles b e l).filterMap openInIndex).map Prod.fst).Perm (finRange γ.numOpen) ↔
      ((l.filterMap closedInIndex).map Prod.fst).Perm (finRange α.numClosed) ∧
        ((l.filterMap openInIndex).map Prod.fst).Perm (finRange α.numOpen) := by
  have h₁ : (((openCircles b e l).filterMap openInIndex).map Prod.fst).Perm
      (((l.filterMap closedInIndex).map Prod.fst).map (fun k => e (.inl k)) ++
        ((l.filterMap openInIndex).map Prod.fst).map fun k => e (.inr k)) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [openCircles, map_cons]
      cases x with
      | closedIn c a => exact ih.cons (e (.inl c))
      | openIn o a => exact (ih.cons (e (.inr o))).trans perm_middle.symm
      | _ => exact ih
  have h₂ : (finRange γ.numOpen).Perm ((finRange α.numClosed).map (fun k => e (.inl k)) ++
      (finRange α.numOpen).map fun k => e (.inr k)) := by
    refine (perm_ext_iff_of_nodup (nodup_finRange _) (nodup_append.2
      ⟨(nodup_finRange _).map (e.injective.comp Sum.inl_injective),
        (nodup_finRange _).map (e.injective.comp Sum.inr_injective), ?_⟩)).2 fun k => ?_
    · simp
    · obtain ⟨k, rfl⟩ := e.surjective k
      cases k <;> simp
  refine ⟨fun h => ?_, fun h => h₁.trans (((h.1.map _).append (h.2.map _)).trans h₂.symm)⟩
  have h' := (h₁.symm.trans h).trans h₂
  exact ⟨CellList.perm_of_perm_map_append (fun k => (e.symm k).getLeft?) (by simp) (by simp) h',
    CellList.perm_of_perm_map_append (fun k => (e.symm k).getRight?) (by simp) (by simp)
      ((perm_append_comm.trans h').trans perm_append_comm)⟩

/-- The boundaries on the boundary circle of the boundary `s`. -/
theorem mem_rim_openCircles_iff (hs : l.opposite s = s) (ha : l.opposite a = a) :
    a ∈ rim (openCircles b e l).next (openCircles b e l).opposite s ↔
      l.faceStep.SameCycle s a := by
  rw [next_openCircles, opposite_openCircles]
  exact mem_rim_iff_of_opposite hs ha

/-- **The new intervals** are alone on their boundary circles. -/
theorem hasEntries_openCircles (hl : l.IsNodal) :
    HasEntries (openCircles b e l) (Set.range fun k => e (.inl k)) := by
  rintro _ ⟨c, rfl⟩ s hs x hx hx'
  rw [openIn_inl_mem_openCircles] at hs
  rw [opposite_openCircles] at hx'
  rw [mem_rim_openCircles_iff (hl.opposite_eq_self hs rfl) hx'] at hx
  obtain ⟨hxs, hxn⟩ := labelAfter_of_closedIn hl hs hx
  obtain ⟨y, hy, hxy⟩ := hl.exists_end hxs
  cases y with
  | edge p q =>
    have hpq := ne_of_edge_mem hl hy
    obtain ⟨hp, hq⟩ := hl.opposite_edge hy
    obtain rfl | rfl := mem_pair.1 hxy
    · exact absurd (hx'.symm.trans hp) hpq
    · exact absurd (hq.symm.trans hx') hpq
  | closedIn c' x' =>
    obtain rfl := mem_singleton.1 hxy
    exact hl.closed_face_unique _ (CellList.mem_closedInSlots.2 ⟨_, hy⟩) _
      (CellList.mem_closedInSlots.2 ⟨_, hs⟩) hx.symm
  | openIn o x' =>
    obtain rfl := mem_singleton.1 hxy
    simp [(hl.openIn_labels o _ hy).2] at hxn
  | openOut o x' =>
    obtain rfl := mem_singleton.1 hxy
    simp [(hl.openOut_labels o _ hy).2] at hxn
  | _ => simp [ends] at hxy

variable (h₁ : ∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b)
  (h₂ : ∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k)

include h₂

include h₁ in
/-- **A surface with intervals in place of incoming circles** is a surface. -/
theorem isNodal_openCircles [IsEmpty (Fin γ.numClosed)] (hl : l.IsNodal) :
    (openCircles b e l).IsNodal := by
  have hn := hl.nodup_slots
  have hb {x : CellItem L _ _ _ _} (hx : x ∈ l) {a : ℕ} (ha : a ∈ x.ends) :
      (openCircles b e l).labelBefore a = some ((l.labelBefore a).getD b) ∧
        (openCircles b e l).labelAfter a = some ((l.labelAfter a).getD b) :=
    ⟨labelBefore_openCircles hn (hl.end_mem_slots hx ha),
      labelAfter_openCircles hn (hl.end_mem_slots hx ha)⟩
  exact ⟨(slots_openCircles b e l).symm ▸ hn,
    by
      rw [slots_openCircles, flatMap_ends_openCircles]
      exact hl.ends_perm,
    (filterMap_annulusIndex_openCircles b e l).symm ▸ hl.annulus_perm,
    .of_eq (Subsingleton.elim _ _),
    perm_openIn_openCircles.2 ⟨hl.closedIn_perm, hl.openIn_perm⟩,
    (filterMap_openOutIndex_openCircles b e l).symm ▸ hl.openOut_perm,
    fun w hw => by
      obtain ⟨x, hx, h⟩ := mem_map.1 hw
      cases x <;> cases h
      simpa using hl.disc_ne_nil _ hx,
    fun c w hw => by
      obtain ⟨x, hx, h⟩ := mem_map.1 hw
      cases x <;> cases h
      simpa using hl.annulus_ne_nil _ _ hx,
    fun p q h => by
      rw [edge_mem_openCircles] at h
      have hp := hb h (a := p) (by simp [ends])
      have hq := hb h (a := q) (by simp [ends])
      rw [hp.1, hp.2, hq.1, hq.2, (hl.edge_labels p q h).1, (hl.edge_labels p q h).2]
      exact ⟨rfl, rfl⟩,
    fun o a h => by
      obtain ⟨k | k, rfl⟩ := e.surjective o
      · rw [openIn_inl_mem_openCircles] at h
        rw [(hb h (by simp [ends])).1, (hb h (by simp [ends])).2, (hl.closedIn_labels k a h).1,
          (hl.closedIn_labels k a h).2, (h₁ k).1, (h₁ k).2]
        exact ⟨rfl, rfl⟩
      · rw [openIn_inr_mem_openCircles] at h
        rw [(hb h (by simp [ends])).1, (hb h (by simp [ends])).2, (hl.openIn_labels k a h).1,
          (hl.openIn_labels k a h).2, (h₂ k).1, (h₂ k).2]
        exact ⟨rfl, rfl⟩,
    fun o a h => by
      rw [openOut_mem_openCircles] at h
      rw [(hb h (by simp [ends])).1, (hb h (by simp [ends])).2, (hl.openOut_labels o a h).1,
        (hl.openOut_labels o a h).2]
      exact ⟨rfl, rfl⟩,
    fun c => isEmptyElim c,
    fun a ha h => by
      rw [slots_openCircles] at ha
      simp [labelAfter_openCircles hn ha] at h,
    fun a ha => by
      obtain ⟨c, -⟩ := CellList.mem_closedInSlots.1 ha
      exact isEmptyElim c⟩

/-- **A surface with incoming circles in place of intervals** is a surface if the intervals are
alone on their boundary circles and exactly the corners on these circles have no brane. -/
theorem isNodal_of_openCircles (hl : (openCircles b e l).IsNodal)
    (h : HasEntries (openCircles b e l) (Set.range fun k => e (.inl k)))
    (hC : ∀ a ∈ l.slots, l.labelAfter a = none ↔
      ∃ s ∈ l.closedInSlots, l.faceStep.SameCycle a s) : l.IsNodal := by
  have hn : l.slots.Nodup := slots_openCircles b e l ▸ hl.nodup_slots
  have hm {x : CellItem L _ _ _ _} (hx : x ∈ l) {a : ℕ} (ha : a ∈ x.ends) : a ∈ l.slots :=
    slots_openCircles b e l ▸ hl.end_mem_slots (mem_map_of_mem hx)
      ((ends_openItem b e x).symm ▸ ha)
  have ho {x : CellItem L _ _ _ _} (hx : x ∈ l) {a : ℕ} (ha : x.ends = [a]) :
      l.opposite a = a :=
    opposite_openCircles b e l ▸ hl.opposite_eq_self (mem_map_of_mem hx)
      ((ends_openItem b e x).trans ha)
  -- the corner before a slot is on the circle of the corner after the opposite slot
  have hb {a : ℕ} (ha : a ∈ l.slots) (ha' : l.opposite a ∈ l.slots) :
      l.labelBefore a = none ↔ l.labelAfter (l.opposite a) = none := by
    obtain ⟨z, rfl⟩ := l.next.surjective a
    have hz : z ∈ l.slots := by simpa using CellList.next_symm_mem_of_nodup ha
    rw [CellList.labelBefore_next, hC _ hz, hC _ ha']
    exact exists_congr fun s => and_congr_right fun _ => sameCycle_apply_left.symm
  have hlabel {a : ℕ} (ha : a ∈ l.slots) :=
    And.intro (labelBefore_openCircles (b := b) (e := e) hn ha)
      (labelAfter_openCircles (b := b) (e := e) hn ha)
  have key {u v : Option L} (h : u = none ↔ v = none) (h' : some (u.getD b) = some (v.getD b)) :
      u = v := by cases u <;> cases v <;> simp_all
  have hrim {c : Fin α.numClosed} {s : ℕ} (hs : closedIn c s ∈ l) {x : CellItem L _ _ _ _}
      (hx : x ∈ l) {a : ℕ} (ha : x.ends = [a]) (h' : l.faceStep.SameCycle s a) : a = s :=
    h _ ⟨c, rfl⟩ s (openIn_inl_mem_openCircles.2 hs) a
      ((mem_rim_openCircles_iff (ho hs rfl) (ho hx ha)).2 h')
      ((opposite_openCircles b e l).symm ▸ ho hx ha)
  -- the intervals are not on the incoming circles
  have hne {x : CellItem L _ _ _ _} (hx : x ∈ l) {a : ℕ} (ha : x.ends = [a])
      (hx' : x.closedInIndex = none) : l.labelBefore a ≠ none ∧ l.labelAfter a ≠ none := by
    have hal := hm hx (a := a) (by simp [ha])
    have : l.labelAfter a ≠ none := fun hn => by
      obtain ⟨s, hs, has⟩ := (hC a hal).1 hn
      obtain ⟨c, hc⟩ := CellList.mem_closedInSlots.1 hs
      obtain rfl := hrim hc hx ha has.symm
      have := hl.eq_of_mem_ends (mem_map_of_mem hx) (mem_map_of_mem hc) (a := a)
        ((ends_openItem b e x).symm ▸ ha ▸ mem_singleton_self a) (mem_singleton_self a)
      cases x <;> simp_all [openItem, closedInIndex]
    exact ⟨by rwa [Ne, hb hal ((ho hx ha).symm ▸ hal), ho hx ha], this⟩
  have hsome {u : Option L} {v : L} (h : u ≠ none) (h' : some (u.getD b) = some v) :
      u = some v := by cases u <;> simp_all
  exact ⟨hn,
    by
      have := hl.ends_perm
      rwa [slots_openCircles, flatMap_ends_openCircles] at this,
    filterMap_annulusIndex_openCircles b e l ▸ hl.annulus_perm,
    (perm_openIn_openCircles.1 hl.openIn_perm).1,
    (perm_openIn_openCircles.1 hl.openIn_perm).2,
    filterMap_openOutIndex_openCircles b e l ▸ hl.openOut_perm,
    fun w hw => by
      simpa using hl.disc_ne_nil _ (mem_map_of_mem hw),
    fun c w hw => by
      simpa using hl.annulus_ne_nil _ _ (mem_map_of_mem hw),
    fun p q hpq => by
      have h₁ := hl.edge_labels p q (edge_mem_openCircles.2 hpq)
      have h₂ := hl.opposite_edge (edge_mem_openCircles.2 hpq)
      have hp := hm hpq (a := p) (by simp [ends])
      have hq := hm hpq (a := q) (by simp [ends])
      rw [opposite_openCircles] at h₂
      rw [(hlabel hp).1, (hlabel hp).2, (hlabel hq).1, (hlabel hq).2] at h₁
      have hp' := hb hp (h₂.1.symm ▸ hq)
      have hq' := hb hq (h₂.2.symm ▸ hp)
      rw [h₂.1] at hp'
      rw [h₂.2] at hq'
      exact ⟨key hq'.symm h₁.1, key hp'.symm h₁.2⟩,
    fun o a hx => by
      have h₁ := hl.openIn_labels _ a (openIn_inr_mem_openCircles.2 hx)
      have h₃ := hne hx rfl rfl
      have ha := hm hx (a := a) (by simp [ends])
      rw [(hlabel ha).1, (hlabel ha).2, (h₂ o).1, (h₂ o).2] at h₁
      exact ⟨hsome h₃.1 h₁.1, hsome h₃.2 h₁.2⟩,
    fun o a hx => by
      have h₁ := hl.openOut_labels _ a (openOut_mem_openCircles.2 hx)
      have h₃ := hne hx rfl rfl
      have ha := hm hx (a := a) (by simp [ends])
      rw [(hlabel ha).1, (hlabel ha).2] at h₁
      exact ⟨hsome h₃.1 h₁.1, hsome h₃.2 h₁.2⟩,
    fun c a hx => by
      have ha := hm hx (a := a) (by simp [ends])
      have h := (hC a ha).2 ⟨a, CellList.mem_closedInSlots.2 ⟨c, hx⟩, .refl _ _⟩
      refine ⟨(hb ha ((ho hx rfl).symm ▸ ha)).2 ?_, h⟩
      rwa [ho hx rfl],
    fun a ha => (hC a ha).1,
    fun a ha s hs has => by
      obtain ⟨c, hc⟩ := CellList.mem_closedInSlots.1 ha
      obtain ⟨c', hc'⟩ := CellList.mem_closedInSlots.1 hs
      exact hrim hc' hc rfl has.symm⟩

end Open

section Close

variable {b e}

/-- The corners on the boundary circles of the intervals in `I`. -/
def entryCorners (l : CellList α β) (I : Set (Fin α.numOpen)) : Set ℕ :=
  {a | ∃ o ∈ I, ∃ s, openIn o s ∈ l ∧ l.faceStep.SameCycle a s}

/-- The corners on the boundary circles of the new intervals were on the incoming circles. -/
theorem mem_entryCorners_openCircles {l : CellList α β} {a : ℕ} :
    a ∈ entryCorners (openCircles b e l) (Set.range fun k => e (.inl k)) ↔
      ∃ s ∈ l.closedInSlots, l.faceStep.SameCycle a s := by
  simp only [entryCorners, Set.mem_ofPred_eq, Set.exists_range_iff, openIn_inl_mem_openCircles,
    faceStep_openCircles, CellList.mem_closedInSlots]
  exact ⟨fun ⟨c, s, h, h'⟩ => ⟨s, ⟨c, h⟩, h'⟩, fun ⟨s, ⟨c, h⟩, h'⟩ => ⟨c, s, h, h'⟩⟩

variable (e) in
/-- A surface with incoming circles in place of some intervals. -/
def closeCircles [IsEmpty (Fin γ.numClosed)] (l : CellList γ β) : CellList α β :=
  l.map (closeItem e (entryCorners l (Set.range fun k => e (.inl k))))

/-- **A surface with incoming circles** is found again. -/
theorem closeCircles_openCircles [IsEmpty (Fin γ.numClosed)] {l : CellList α β} (hl : l.IsNodal) :
    closeCircles e (openCircles b e l) = l := by
  refine map_map.trans ((map_congr_left fun x hx => ?_).trans l.map_id)
  refine closeItem_openItem b e fun p hp => ?_
  rw [mem_entryCorners_openCircles, ← labelAfter_eq_none_iff hl (mem_map_of_mem
    (mem_flatMap.2 ⟨x, hx, hp⟩)), CellList.labelAfter_eq hl.nodup_slots hx hp]

variable {l : CellList γ β} (h₁ : ∀ k, γ.src (e (.inl k)) = b ∧ γ.tgt (e (.inl k)) = b)
  (hl : l.IsNodal) (h : HasEntries l (Set.range fun k => e (.inl k)))

include hl in
/-- Without incoming circles every corner has a brane. -/
theorem labelAfter_ne_none [IsEmpty (Fin γ.numClosed)] {a : ℕ} (ha : a ∈ l.slots) :
    l.labelAfter a ≠ none :=
  hl.labelAfter_ne_none (by rw [← Fintype.card_fin γ.numClosed, Fintype.card_eq_zero]) ha

include h₁ hl h

/-- The boundary circle of a new interval has a single brane. -/
theorem labelAfter_of_mem_entryCorners {a : ℕ}
    (ha : a ∈ entryCorners l (Set.range fun k => e (.inl k))) : l.labelAfter a = some b := by
  obtain ⟨_, ⟨k, rfl⟩, s, hs, has⟩ := ha
  have hlab := hl.openIn_labels _ s hs
  refine (mem_of_sameCycle (S := {x | x ∈ l.slots ∧ l.faceStep.SameCycle s x ∧
    l.labelAfter x = some b}) (l.slots.finite_toSet.subset fun _ hx => hx.1)
    (fun x ⟨hx, hsx, hxb⟩ => ?_) has.symm ⟨hl.end_mem_slots hs (by simp [ends]), .refl _ _,
      hlab.2.trans (congrArg _ (h₁ k).2)⟩).2.2
  have hn := hl.next_mem_slots hx
  have hsx' := sameCycle_apply_right.2 hsx
  by_cases ho : l.opposite (l.next x) = l.next x
  · have hf : l.faceStep x = l.next x := ho
    rw [hf] at hsx' ⊢
    have : l.next x = s := h _ ⟨k, rfl⟩ s hs _
      ((mem_rim_iff_of_opposite (hl.opposite_eq_self hs rfl) ho).2 hsx') ho
    rw [this] at hn ⊢
    exact ⟨hn, .refl _ _, hlab.2.trans (congrArg _ (h₁ k).2)⟩
  · obtain ⟨h₃, h₄⟩ := labelAfter_opposite hl hn ho
    exact ⟨h₃, hsx', h₄.trans ((CellList.labelBefore_next x).trans hxb)⟩

/-- **A surface whose new intervals are alone** on their boundary circles is found again. -/
theorem openCircles_closeCircles [IsEmpty (Fin γ.numClosed)] :
    openCircles b e (closeCircles e l) = l := by
  refine map_map.trans ((map_congr_left fun x hx => ?_).trans l.map_id)
  refine openItem_closeItem b e fun p hp => ?_
  have hp' : p.1 ∈ l.slots := mem_map_of_mem (mem_flatMap.2 ⟨x, hx, hp⟩)
  rw [← CellList.labelAfter_eq hl.nodup_slots hx hp]
  exact ⟨labelAfter_ne_none hl hp', labelAfter_of_mem_entryCorners h₁ hl h⟩

/-- **A surface with incoming circles in place of the new intervals** is a surface. -/
theorem isNodal_closeCircles [IsEmpty (Fin γ.numClosed)]
    (h₂ : ∀ k, γ.src (e (.inr k)) = α.src k ∧ γ.tgt (e (.inr k)) = α.tgt k) :
    (closeCircles e l).IsNodal := by
  have he := openCircles_closeCircles h₁ hl h
  refine isNodal_of_openCircles (b := b) (e := e) h₂ (he.symm ▸ hl) (he.symm ▸ h) fun a ha => ?_
  have hn : (closeCircles e l).slots.Nodup := slots_openCircles b e _ ▸ he.symm ▸ hl.nodup_slots
  rw [← mem_entryCorners_openCircles (b := b), he]
  obtain ⟨⟨a, v⟩, h', rfl⟩ := mem_map.1 ha
  obtain ⟨_, hx', h'⟩ := mem_flatMap.1 h'
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
  rw [CellList.labelAfter_eq hn hx' h']
  rw [word_closeItem] at h'
  obtain ⟨p, hp, h''⟩ := mem_map.1 h'
  have := labelAfter_ne_none hl (mem_map_of_mem (f := Prod.fst) (mem_flatMap.2 ⟨x, hx, hp⟩))
  rw [CellList.labelAfter_eq hl.nodup_slots hx hp] at this
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h''
  simp [this]

end Close

end FurtherNotions.CircleCap

end
