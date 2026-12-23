/-
Surfaces with rims that no annulus touches.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.HomPresentation
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Range

/-!
# Rims that no annulus touches

Grafting a surface with open boundary onto standard annuli keeps its rims, and the annuli do not
touch them.  Every surface with such rims arises in this way, so the chains of these surfaces are
the composites of chains with rims and the generators of the circles.

## Main results

* `FurtherNotions.CircleCap.hasFreeRims_graft_iff`: the rims of a graft.
* `FurtherNotions.CircleCap.HasFreeRims.cut`: the rims of the open part of a surface.
* `FurtherNotions.CircleCap.iSup_map_range_rimsProj`: the chains of the surfaces with such rims.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList
open Equiv Perm MulAction List
open scoped Pointwise

section Ribbon

variable {σ τ σ' τ' : Perm ℕ} {A N : Set ℕ} {e : ℕ → ℕ}

/-- A part of a ribbon graph that is joined to the rest at slots off the rims has these rims. -/
theorem IsRims.of_part (h : IsRims σ' τ' (e '' A)) (he : Function.Injective e)
    (hσ : ∀ x, σ' (e x) = e (σ x)) (hττ : ∀ y, τ' (τ' y) = y)
    (hτ : ∀ x, τ' (e x) = e (τ x) ∨
      τ x = x ∧ ∀ s ∈ A, e x ∉ rim σ' τ' (e s) ∧ τ' (e x) ∉ rim σ' τ' (e s)) :
    IsRims σ τ A := by
  have key {s x : ℕ} (hs : s ∈ A) (hx : x ∈ rim σ τ s) : e x ∈ rim σ' τ' (e s) := by
    have hst : σ * τ ∈ stabilizer (Perm ℕ) (e ⁻¹' rim σ' τ' (e s)) :=
      mem_stabilizer_set.2 fun x => by
        simp only [Set.mem_preimage, Perm.smul_def, Perm.mul_apply]
        rcases hτ x with h | ⟨h, h'⟩
        · rw [← hσ, ← h, next_mem_rim_iff]
        · refine iff_of_false ?_ (h' s hs).1
          rw [h, ← hσ, ← hττ (e x), next_mem_rim_iff]
          exact (h' s hs).2
    exact (mem_iff_of_sameCycle hst hx).1 self_mem_rim
  refine .mk' (fun s hs x hx hx' => he ?_) fun S hS h₁ h₂ => ?_
  · refine h.eq_of_opposite _ ⟨s, hs, rfl⟩ _ (key hs hx) ?_
    rcases hτ x with h | ⟨-, h'⟩
    · rw [h, hx']
    · exact absurd (key hs hx) (h' s hs).1
  · by_cases hall : ∀ x ∈ S, τ' (e x) = e (τ x)
    · obtain ⟨_, ⟨x, hx, rfl⟩, h'⟩ := h.exists_notMem (hS.image e)
        (mem_stabilizer_set.2 fun y => by
          constructor
          · rintro ⟨x, hx, hxy⟩
            obtain ⟨x, rfl⟩ := σ.surjective x
            exact ⟨x, (mem_stabilizer_set.1 h₁ x).1 hx, σ'.injective ((hσ x).trans hxy)⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨σ x, (mem_stabilizer_set.1 h₁ x).2 hx, (hσ x).symm⟩)
        (mem_stabilizer_set.2 fun y => by
          constructor
          · rintro ⟨x, hx, hxy⟩
            exact ⟨τ x, (mem_stabilizer_set.1 h₂ x).2 hx,
              ((hall x hx).symm.trans (congrArg τ' hxy)).trans (hττ y)⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨τ x, (mem_stabilizer_set.1 h₂ x).2 hx, (hall x hx).symm⟩)
      exact ⟨x, hx, fun s hs hx' => h' _ ⟨s, hs, rfl⟩ (key hs hx')⟩
    · push Not at hall
      obtain ⟨x, hx, hx'⟩ := hall
      exact ⟨x, hx, fun s hs h => (((hτ x).resolve_left hx').2 s hs).1 (key hs h)⟩

/-- Changing the discs off the rims keeps the rims. -/
theorem IsRims.image_of_notMem (h : IsRims σ τ A) (he : Function.Injective e)
    (hN : ∀ x, σ x ∈ N ↔ x ∈ N) (hσ : ∀ x ∉ N, σ' (e x) = e (σ x))
    (hτ : ∀ x, τ' (e x) = e (τ x)) (hA : ∀ x ∈ N, ∀ s ∈ A, x ∉ rim σ τ s) :
    IsRims σ' τ' (e '' A) := by
  have key {s y : ℕ} (hs : s ∈ A) (hy : y ∈ rim σ' τ' (e s)) : ∃ x ∈ rim σ τ s, e x = y := by
    have step (x : ℕ) (hx : x ∈ rim σ τ s) : (σ' * τ') (e x) = e ((σ * τ) x) := by
      rw [Perm.mul_apply, hτ, hσ _ fun h => hA _ ((hN _).2 h) s hs (next_mem_rim_iff.2 hx),
        Perm.mul_apply]
    have hst : σ' * τ' ∈ stabilizer (Perm ℕ) (e '' rim σ τ s) := mem_stabilizer_set.2 fun y => by
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨x, rfl⟩ := (σ * τ).surjective x
        rw [Perm.mul_apply, next_mem_rim_iff] at hx
        exact ⟨x, hx, (σ' * τ').injective ((step x hx).trans hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, next_mem_rim_iff.2 hx, (step x hx).symm⟩
    exact (mem_iff_of_sameCycle hst hy).1 ⟨s, self_mem_rim, rfl⟩
  refine .mk' ?_ fun S hS h₁ h₂ => ?_
  · rintro _ ⟨s, hs, rfl⟩ y hy hy'
    obtain ⟨x, hx, rfl⟩ := key hs hy
    exact congrArg e (h.eq_of_opposite s hs x hx (he ((hτ x).symm.trans hy')))
  · by_contra! hall
    have hS' {y : ℕ} (hy : y ∈ S) : ∃ s ∈ A, ∃ x ∈ rim σ τ s, e x = y := by
      obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := hall y hy
      exact ⟨s, hs, key hs h⟩
    have hS'' {x : ℕ} (hx : e x ∈ S) : ∃ s ∈ A, x ∈ rim σ τ s := by
      obtain ⟨s, hs, x', hx', h⟩ := hS' hx
      exact ⟨s, hs, he h ▸ hx'⟩
    have hx {x : ℕ} (hx : e x ∈ S) : x ∉ N := fun hx' => by
      obtain ⟨s, hs, h⟩ := hS'' hx
      exact hA x hx' s hs h
    obtain ⟨y, hy⟩ := hS
    obtain ⟨-, -, x, -, rfl⟩ := hS' hy
    obtain ⟨x, hx, hx'⟩ := h.exists_notMem (S := e ⁻¹' S) ⟨x, hy⟩
      (mem_stabilizer_set.2 fun x => by
        simp only [Set.mem_preimage, Perm.smul_def]
        constructor
        · intro h
          rw [← hσ x fun h' => hx h ((hN x).2 h')] at h
          exact (mem_stabilizer_set.1 h₁ _).1 h
        · intro h
          rw [← hσ x (hx h)]
          exact (mem_stabilizer_set.1 h₁ _).2 h)
      (mem_stabilizer_set.2 fun x => by
        rw [Perm.smul_def, Set.mem_preimage, ← hτ]
        exact mem_stabilizer_set.1 h₂ (e x))
    obtain ⟨s, hs, h⟩ := hS'' hx
    exact hx' s hs h

end Ribbon

variable {L : Type u} {α β : OpenClosedBoundary L} {w : Fin β.numClosed → List L}

section Graft

variable {m : CellList α (cutBoundary β w)} (hm : m.IsNodal)

include hm

/-- The next slots of the open part of a graft. -/
theorem next_graft (a : ℕ) : (graft w m).next (2 * a) = 2 * m.next a := by
  have hn := nodup_slots_graft hm
  by_cases ha : a ∈ m.slots
  · obtain ⟨x, hx, hax⟩ := mem_slots.1 ha
    have hw' : (graftItem w x).word.map Prod.fst = (x.word.map Prod.fst).map (2 * ·) := by
      rw [word_graftItem, List.map_map, List.map_map]
      rfl
    rw [next_apply_of_mem_word hn (mem_append_right _ (mem_map_of_mem hx))
      (hw' ▸ mem_map_of_mem hax), hw', formPerm_map_apply two_mul_injective,
      next_apply_of_mem_word hm.nodup_slots hx hax]
  · rw [next_apply_of_notMem ha, next_apply_of_notMem]
    rw [slots_graft, mem_append, mem_map, mem_map]
    rintro (⟨z, -, h⟩ | ⟨b, hb, h⟩)
    · simp only [cornerSlot, graftSlot] at h
      omega
    · exact ha (two_mul_injective h ▸ hb)

/-- The edges of the open part of a graft: an interval at a corner is joined to the annulus. -/
theorem opposite_graft (hα : α.numClosed = 0) (hw : ∀ c, w c ≠ []) (a : ℕ) :
    (graft w m).opposite (2 * a) = 2 * m.opposite a ∨
      ∃ z, openOut (cutSlot β w (.inr z)) a ∈ m ∧
        (graft w m).opposite (2 * a) = cornerSlot w z := by
  have hs := hm.graft hα hw
  have mem {x} (hx : x ∈ m) : graftItem w x ∈ graft w m := mem_append_right _ (mem_map_of_mem hx)
  by_cases ha : a ∈ m.slots
  · obtain ⟨x, hx, hax⟩ := hm.exists_end ha
    have hx' := mem hx
    cases x with
    | edge p q =>
      obtain ⟨h₁, h₂⟩ := hm.opposite_edge hx
      obtain ⟨h₃, h₄⟩ := hs.opposite_edge hx'
      rcases mem_pair.1 hax with rfl | rfl
      · exact .inl (by rw [h₃, h₁])
      · exact .inl (by rw [h₄, h₂])
    | openOut j b =>
      obtain rfl := mem_singleton.1 hax
      obtain ⟨z, rfl⟩ := (cutSlot β w).surjective j
      simp only [graftItem, Equiv.symm_apply_apply] at hx'
      cases z with
      | inl o => exact .inl (by rw [hs.opposite_eq_self hx' rfl, hm.opposite_eq_self hx rfl])
      | inr z => exact .inr ⟨z, hx, (hs.opposite_edge hx').2⟩
    | openIn j b =>
      obtain rfl := mem_singleton.1 hax
      exact .inl (by rw [hs.opposite_eq_self hx' rfl, hm.opposite_eq_self hx rfl])
    | closedIn j b =>
      obtain rfl := mem_singleton.1 hax
      exact .inl (by rw [hs.opposite_eq_self hx' rfl, hm.opposite_eq_self hx rfl])
    | freeDisc c => simp [ends] at hax
    | disc v => simp [ends] at hax
    | annulus c v => simp [ends] at hax
  · refine .inl ?_
    rw [opposite_apply_of_notMem hm ha, opposite_apply_of_notMem hs]
    rw [slots_graft, mem_append, mem_map, mem_map]
    rintro (⟨z, -, h⟩ | ⟨b, hb, h⟩)
    · simp only [cornerSlot, graftSlot] at h
      omega
    · exact ha (two_mul_injective h ▸ hb)

omit hm in
/-- The slots of the annuli of a graft. -/
theorem exists_eq_cornerSlot {c : Fin β.numClosed} {v : List (ℕ × Option L)}
    (h : annulus c v ∈ graft w m) {a : ℕ} (ha : a ∈ v.map Prod.fst) : ∃ z, a = cornerSlot w z := by
  rcases mem_append.1 h with h | h
  · obtain ⟨c, -, e⟩ := mem_map.1 h
    cases e
    obtain ⟨k, -, rfl⟩ := by simpa using ha
    exact ⟨_, rfl⟩
  · obtain ⟨x, -, e⟩ := mem_map.1 h
    cases x with
    | annulus c v => exact c.elim0
    | openOut j a =>
      simp only [graftItem] at e
      split at e <;> cases e
    | _ => cases e

omit hm in
/-- The outgoing open boundaries of a graft. -/
theorem outSlots_graft (J : Set (Fin β.numOpen)) :
    outSlots (graft w m) J = (2 * ·) '' outSlots m ((fun o => cutSlot β w (.inl o)) '' J) := by
  ext s
  constructor
  · rintro ⟨o, ho, h⟩
    rcases mem_append.1 h with h | h
    · simp [graftAnnuli] at h
    · obtain ⟨x, hx, e⟩ := mem_map.1 h
      cases x with
      | openOut j a =>
        obtain ⟨z, rfl⟩ := (cutSlot β w).surjective j
        simp only [graftItem, Equiv.symm_apply_apply] at e
        cases z with
        | inl o' =>
          cases e
          exact ⟨a, ⟨_, ⟨_, ho, rfl⟩, hx⟩, rfl⟩
        | inr z => cases e
      | annulus c v => exact c.elim0
      | _ => cases e
  · rintro ⟨a, ⟨_, ⟨o, ho, rfl⟩, h⟩, rfl⟩
    exact ⟨o, ho, mem_append_right _ (mem_map.2 ⟨_, h, by simp [graftItem]⟩)⟩

/-- **Grafting onto standard annuli** keeps the rims, and the annuli do not touch them; all
surfaces with such rims arise so. -/
theorem hasFreeRims_graft_iff (hα : α.numClosed = 0) (hw : ∀ c, w c ≠ [])
    {J : Set (Fin β.numOpen)} :
    HasFreeRims (graft w m) J ↔ HasRims m ((fun o => cutSlot β w (.inl o)) '' J) := by
  have hs := hm.graft hα hw
  constructor
  · intro h
    have h' := h.hasRims
    rw [HasRims, outSlots_graft] at h'
    refine h'.of_part two_mul_injective (next_graft hm) (opposite_opposite hs) fun x => ?_
    obtain h₁ | ⟨z, hz, h₁⟩ := opposite_graft hm hα hw x
    · exact .inl h₁
    · refine .inr ⟨hm.opposite_eq_self hz rfl, fun s hs' => ?_⟩
      have hz' : annulus z.1 _ ∈ graft w m :=
        mem_append_left _ (mem_map_of_mem (mem_finRange z.1))
      have hzv : cornerSlot w z ∈ (((finRange (w z.1).length).map fun k =>
          (graftSlot (cutSlot β w (.inr ⟨z.1, k⟩)), some ((w z.1).get k))).map Prod.fst) := by simp
      have hn := next_apply_of_mem_word hs.nodup_slots hz' hzv
      have hs'' : 2 * s ∈ outSlots (graft w m) J := outSlots_graft J ▸ ⟨s, hs', rfl⟩
      refine ⟨fun hx => h.notMem _ _ hz' _ (formPerm_apply_mem_of_mem hzv) _ hs'' ?_,
        h₁ ▸ h.notMem _ _ hz' _ hzv _ hs''⟩
      rwa [← next_mem_rim_iff, h₁, hn] at hx
  · intro h
    have key (s) (hs' : s ∈ outSlots m ((fun o => cutSlot β w (.inl o)) '' J)) (x)
        (hx : x ∈ rim m.next m.opposite s) : (graft w m).opposite (2 * x) = 2 * m.opposite x := by
      obtain h₁ | ⟨z, hz, h₁⟩ := opposite_graft hm hα hw x
      · exact h₁
      · obtain rfl := h.eq_of_opposite s hs' x hx (hm.opposite_eq_self hz rfl)
        obtain ⟨_, ⟨o, ho, rfl⟩, h₂⟩ := hs'
        have := hm.eq_of_mem_ends hz h₂ (a := x) (by simp [ends]) (by simp [ends])
        simp at this
    refine ⟨?_, fun c v hv a ha s hs' hx => ?_⟩
    · rw [HasRims, outSlots_graft]
      exact IsRims.image h two_mul_injective (next_graft hm) key (opposite_opposite hm)
    · rw [outSlots_graft] at hs'
      obtain ⟨s, hs', rfl⟩ := hs'
      obtain ⟨x, -, rfl⟩ := (mem_rim_image (next_graft hm) (key s hs')).1 hx
      obtain ⟨z, hz⟩ := exists_eq_cornerSlot hv ha
      simp only [cornerSlot, graftSlot] at hz
      omega

end Graft

section Cut

variable {l : CellList α β} (hl : l.IsNodal) (hw : HasWords w l)

include hl hw

/-- The next slots of the open part of a surface, off the annuli. -/
theorem next_cut {a : ℕ} (ha : ∀ c v, annulus c v ∈ l → a ∉ v.map Prod.fst) :
    (cut w l).next (2 * a) = 2 * l.next a := by
  have hn := nodup_slots_cut hl hw
  by_cases ha' : a ∈ l.slots
  · obtain ⟨x, hx, hax⟩ := mem_slots.1 ha'
    cases x with
    | disc v =>
      have hw' : (v.map (Prod.map (2 * ·) id)).map Prod.fst = (v.map Prod.fst).map (2 * ·) := by
        simp [Function.comp_def]
      have h₁ := next_apply_of_mem_word hn (mem_cut.2 ⟨_, hx, mem_cons_self⟩) (a := 2 * a)
        (hw'.symm ▸ mem_map_of_mem hax)
      have h₂ := next_apply_of_mem_word hl.nodup_slots hx hax
      rw [h₁, h₂]
      exact (congrArg (fun v => formPerm v (2 * a)) hw').trans
        (formPerm_map_apply two_mul_injective _ a)
    | annulus c v => exact absurd hax (ha c v hx)
    | _ => simp [word] at hax
  · rw [next_apply_of_notMem ha', next_apply_of_notMem]
    rw [(slots_ends_cut hw).1.mem_iff, mem_append, mem_map, mem_map]
    rintro (⟨b, hb, h⟩ | ⟨b, -, h⟩)
    · exact ha' (two_mul_injective h ▸ hb)
    · omega

/-- The edges of the open part of a surface. -/
theorem opposite_cut (hα : α.numClosed = 0) (a : ℕ) :
    (cut w l).opposite (2 * a) = 2 * l.opposite a := by
  have hs := hl.cut hw hα
  by_cases ha : a ∈ l.slots
  · obtain ⟨x, hx, hax⟩ := hl.exists_end ha
    have mem {y} (hy : y ∈ cutItem w x) : y ∈ cut w l := mem_cut.2 ⟨x, hx, hy⟩
    cases x with
    | edge p q =>
      obtain ⟨h₁, h₂⟩ := hl.opposite_edge hx
      obtain ⟨h₃, h₄⟩ := hs.opposite_edge (mem mem_cons_self)
      rcases mem_pair.1 hax with rfl | rfl
      · rw [h₃, h₁]
      · rw [h₄, h₂]
    | openOut j b =>
      obtain rfl := mem_singleton.1 hax
      rw [hs.opposite_eq_self (mem mem_cons_self) rfl, hl.opposite_eq_self hx rfl]
    | openIn j b =>
      obtain rfl := mem_singleton.1 hax
      rw [hs.opposite_eq_self (mem mem_cons_self) rfl, hl.opposite_eq_self hx rfl]
    | closedIn j b =>
      obtain rfl := mem_singleton.1 hax
      rw [hs.opposite_eq_self (mem mem_cons_self) rfl, hl.opposite_eq_self hx rfl]
    | freeDisc c => simp [ends] at hax
    | disc v => simp [ends] at hax
    | annulus c v => simp [ends] at hax
  · rw [opposite_apply_of_notMem hl ha, opposite_apply_of_notMem hs]
    rw [(slots_ends_cut hw).1.mem_iff, mem_append, mem_map, mem_map]
    rintro (⟨b, hb, h⟩ | ⟨b, -, h⟩)
    · exact ha (two_mul_injective h ▸ hb)
    · omega

omit hl in
/-- The outgoing open boundaries of the open part of a surface. -/
theorem outSlots_cut (J : Set (Fin β.numOpen)) :
    outSlots (cut w l) ((fun o => cutSlot β w (.inl o)) '' J) = (2 * ·) '' outSlots l J := by
  ext s
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, h⟩
    obtain ⟨x, hx, hs⟩ := mem_cut.1 h
    cases x with
    | openOut j a =>
      obtain ⟨h₁, rfl⟩ := openOut.inj (mem_singleton.1 hs)
      obtain rfl := Sum.inl_injective ((cutSlot β w).injective h₁)
      exact ⟨a, ⟨_, ho, hx⟩, rfl⟩
    | annulus c v =>
      rw [cutItem_annulus w (by simpa using congrArg length (hw c v hx))] at hs
      simp [cornerStrip] at hs
    | _ => simp [cutItem] at hs
  · rintro ⟨a, ⟨o, ho, h⟩, rfl⟩
    exact ⟨_, ⟨o, ho, rfl⟩, mem_cut.2 ⟨_, h, mem_cons_self⟩⟩

/-- **Cutting off the annuli** of a surface keeps rims that the annuli do not touch. -/
theorem HasFreeRims.cut (hα : α.numClosed = 0) {J : Set (Fin β.numOpen)} (h : HasFreeRims l J) :
    HasRims (cut w l) ((fun o => cutSlot β w (.inl o)) '' J) := by
  rw [HasRims, outSlots_cut hw]
  refine h.hasRims.image_of_notMem (N := {a | ∃ c v, annulus c v ∈ l ∧ a ∈ v.map Prod.fst})
    two_mul_injective (fun x => ?_)
    (fun x hx => next_cut hl hw fun c v hv hx' => hx ⟨c, v, hv, hx'⟩)
    (opposite_cut hl hw hα) fun x ⟨c, v, hv, hx⟩ s hs => h.notMem c v hv x hx s hs
  constructor
  · rintro ⟨c, v, hv, hx⟩
    refine ⟨c, v, hv, ?_⟩
    have := (sameCycle_next_iff hl.nodup_slots hv hx (b := x)).1
    exact this ⟨-1, by simp⟩
  · rintro ⟨c, v, hv, hx⟩
    exact ⟨c, v, hv, (sameCycle_next_iff hl.nodup_slots hv hx).1 ⟨1, by simp⟩⟩

end Cut

section Union

variable {K L : Type u} [Field K] [CharZero K] {d : ℤ} {α Y : OpenClosedBoundary L}
  (hY : Y.numClosed = 0)

/-- The words of a boundary type without circles. -/
def noWords : Words Y := ⟨fun c => (Fin.cast hY c).elim0, fun c => (Fin.cast hY c).elim0⟩

/-- A boundary type without circles is the target of its generator. -/
def noWordsIso : BoundaryIso Y (cutBoundary Y (noWords hY).1) where
  closed := finCongr hY
  intervals :=
    haveI : IsEmpty (Σ c, Fin ((noWords hY).1 c).length) := ⟨fun z => (Fin.cast hY z.1).elim0⟩
    (Equiv.sumEmpty _ _).symm.trans (cutSlot Y _)
  src_eq o := by simp
  tgt_eq o := by simp

/-- The generator of a boundary type without circles consists of strips. -/
theorem glueChain_noWordsIso : glueChain K d Y _ Y (surfaceRelabel K d (noWordsIso hY))
    (chainClass K d (genCell (noWords hY).1)) = surfaceId K d Y := by
  have h₀ : finRange Y.numClosed = [] := by simp [hY]
  rw [glueChain_genCell hY, surfaceRelabel,
    graftChain_chainClass _ _ _ (isNodal_relabelling_iso (noWordsIso hY)),
    ← surfaceRelabel_refl, surfaceRelabel]
  refine Eq.trans (congrArg _ ?_) (chainClass_map_mapSlots_of_injOn
    (isNodal_relabelling_iso (BoundaryIso.refl Y)) (g := (2 * ·)) fun _ _ _ _ h => by omega)
  rw [graft, graftAnnuli, relabelling, relabelling, h₀]
  simp only [map_nil, flatMap_nil, append_nil, nil_append, map_flatMap]
  refine flatMap_congr fun o _ => ?_
  simp [graftItem, noWordsIso, mapSlots, BoundaryIso.refl]

variable {C : OpenClosedBoundary L} (w : Words C)

/-- The target of the generator of a union with a boundary type without circles. -/
def besideIso : BoundaryIso (Y.union (cutBoundary C w.1))
    (cutBoundary (Y.union C) (unionWords (noWords hY).1 w.1)) :=
  ((noWordsIso hY).union (BoundaryIso.refl _)).trans (cutUnion _ _)

theorem besideIso_intervals (o : Fin Y.numOpen) : (besideIso hY w).intervals (Fin.castAdd _ o) =
    cutSlot (Y.union C) _ (.inl (Fin.castAdd _ o)) :=
  (congrArg (intervalUnion _ _) (BoundaryIso.union_intervals_castAdd _ _ o)).trans
    (intervalUnion_open_left _ _ o)

/-- The generator of a union with a boundary type without circles. -/
theorem unionChains_surfaceId_genCell :
    unionChains K d Y Y _ _ (surfaceId K d Y) (chainClass K d (genCell w.1)) =
      glueChain K d _ _ _ (surfaceRelabel K d (besideIso hY w))
        (chainClass K d (genCell (unionWords (noWords hY).1 w.1))) := by
  have h : (genCell (unionWords (noWords hY).1 w.1)).IsNodal :=
    isNodal_genCell _ (wordsUnion Y C (noWords hY, w)).2
  have h₁ : glueChain K d _ _ _ (surfaceRelabel K d (cutUnion (noWords hY).1 w.1))
      (chainClass K d (genCell (unionWords (noWords hY).1 w.1))) =
      unionChains K d _ Y _ C (chainClass K d (genCell (noWords hY).1))
        (chainClass K d (genCell w.1)) := by
    rw [surfaceRelabel, glueChain_chainClass (isNodal_relabelling_iso _) h,
      glueSum_relabelling_iso_left _ h, ← chainClass_disjointUnion_genCell,
      unionChains_chainClass]
  rw [besideIso, ← glueChain_surfaceRelabel, glueChain_assoc, h₁, ← unionChains_surfaceRelabel,
    glueChain_unionChains _ _ (surfaceRelabel_mem _) (chainClass_mem _),
    glueChain_noWordsIso, surfaceRelabel_refl, surfaceId_comp, zero_mul, Int.negOnePow_zero,
    Units.val_one, Int.cast_one, chains_one_smul]

theorem unionWords_noWords_ne_nil (c : Fin (Y.union C).numClosed) :
    unionWords (noWords hY).1 w.1 c ≠ [] :=
  (wordsUnion Y C (noWords hY, w)).2 c

/-- Gluing a surface and standard annuli. -/
theorem glueChain_unionChains_genCell (hα : α.numClosed = 0)
    {m : CellList α (Y.union (cutBoundary C w.1))} (hm : m.IsNodal) :
    glueChain K d α _ (Y.union C) (chainClass K d m)
        (unionChains K d Y Y _ _ (surfaceId K d Y) (chainClass K d (genCell w.1))) =
      chainClass K d (graft (unionWords (noWords hY).1 w.1)
        (m.reindex (BoundaryIso.refl α) (besideIso hY w))) := by
  rw [unionChains_surfaceId_genCell hY, ← glueChain_assoc, surfaceRelabel,
    glueChain_chainClass hm (isNodal_relabelling_iso _), glueSum_relabelling_iso_right _ hm]
  exact (glueChain_genCell hα ⟨_, unionWords_noWords_ne_nil hY w⟩ _).trans
    (graftChain_chainClass K hα _ (hm.reindex _ _))

theorem hasFreeRims_graft_reindex_iff (hα : α.numClosed = 0) {J : Set (Fin Y.numOpen)}
    {m : CellList α (Y.union (cutBoundary C w.1))} (hm : m.IsNodal) :
    HasFreeRims (graft (unionWords (noWords hY).1 w.1)
        (m.reindex (BoundaryIso.refl α) (besideIso hY w))) (Fin.castAdd _ '' J) ↔
      HasRims m (Fin.castAdd _ '' J) := by
  have h := hasFreeRims_graft_iff (hm.reindex (BoundaryIso.refl α) (besideIso hY w)) hα
    (unionWords_noWords_ne_nil hY w) (J := Fin.castAdd _ '' J)
  have e : (fun o => cutSlot (Y.union C) (unionWords (noWords hY).1 w.1) (.inl o)) ''
      (Fin.castAdd _ '' J) = (besideIso hY w).intervals '' (Fin.castAdd _ '' J) := by
    ext x
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨_, ⟨o, ho, rfl⟩, besideIso_intervals hY w o⟩
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨_, ⟨o, ho, rfl⟩, (besideIso_intervals hY w o).symm⟩
  rw [h, e, hasRims_reindex_iff]

end Union

variable {K L : Type u} [Field K] [CharZero K] {d : ℤ} {α C Y : OpenClosedBoundary L}

/-- **The surfaces with rims that no annulus touches** are glued from surfaces with rims and
standard annuli. -/
theorem iSup_map_range_rimsProj (hα : α.numClosed = 0) (hY : Y.numClosed = 0)
    (J : Set (Fin Y.numOpen)) :
    ⨆ w : Words C, (LinearMap.range (rimsProj K d α (Fin.castAdd _ '' J :
        Set (Fin (Y.union (cutBoundary C w.1)).numOpen)))).map
        ((glueChain K d α _ (Y.union C)).flip
          (unionChains K d Y Y _ _ (surfaceId K d Y) (chainClass K d (genCell w.1)))) =
      freeRimChains K d α (Fin.castAdd _ '' J) := by
  refine le_antisymm (iSup_le fun w => ?_) (Submodule.span_le.2 ?_)
  · rw [range_rimsProj, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, hm, -, h, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, (hm.reindex _ _).graft hα (unionWords_noWords_ne_nil hY w),
      (hasFreeRims_graft_reindex_iff hY w hα hm).2 h, glueChain_unionChains_genCell hY w hα hm⟩
  · rintro _ ⟨l, hl, h, rfl⟩
    obtain ⟨W, hW, hW'⟩ := exists_hasWords hl hα
    obtain ⟨⟨w₀, w⟩, hw⟩ := (wordsUnion Y C).surjective ⟨W, hW'⟩
    obtain rfl : w₀ = noWords hY := Subtype.ext (funext fun c => (Fin.cast hY c).elim0)
    obtain rfl : unionWords (noWords hY).1 w.1 = W := congrArg Subtype.val hw
    have e : ((cut (unionWords (noWords hY).1 w.1) l).reindex (BoundaryIso.refl α)
        (besideIso hY w).symm).reindex (BoundaryIso.refl α) (besideIso hY w) =
          cut (unionWords (noWords hY).1 w.1) l := by
      rw [reindex_reindex, BoundaryIso.symm_trans_self, BoundaryIso.trans_refl]
      exact reindex_refl _
    have hm := hl.cut hW hα
    have hm' := hm.reindex (BoundaryIso.refl α) (besideIso hY w).symm
    have h' := (hasFreeRims_graft_iff hm hα hW').2 (h.cut hl hW hα)
    rw [← e, hasFreeRims_graft_reindex_iff hY w hα hm'] at h'
    rw [SetLike.mem_coe, chainClass_eq_graft_cut K d hα hW' hl hW,
      graftChain_chainClass K hα hW' hm, ← e, ← glueChain_unionChains_genCell hY w hα hm']
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem w
      ⟨_, ⟨_, rimsProj_chainClass hm' h'⟩, rfl⟩)

end FurtherNotions.CircleCap

end
