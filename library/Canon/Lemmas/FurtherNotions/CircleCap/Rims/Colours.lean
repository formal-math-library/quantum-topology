/-
Colours on the free boundary of a surface.
-/
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Chains
import Canon.Lemmas.ChainFactorization.OpenPresentation.Joins
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Entries

/-!
# Colours on the free boundary

A surface may carry colours beside its branes, one on each piece of the free boundary.  When all
pieces have different colours, the boundary types alone show which incoming intervals are alone on
their boundary circles: those with the same colour on both sides.

## Main definitions

* `FurtherNotions.CircleCap.colourEnds`: a boundary type with colours on the ends of its intervals.

## Main results

* `FurtherNotions.CircleCap.hasEntries_iff`: entries in terms of the boundary types.
* `FurtherNotions.CircleCap.exists_colouring`: surfaces with different colours on all pieces.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList Equiv Perm MulAction
open scoped Pointwise

variable {L L' : Type u} {α β : OpenClosedBoundary L} {l : CellList α β} {D : Type}

/-- The brane before a slot with an edge is that before the next slot on the boundary circle. -/
theorem labelBefore_walk (hl : l.IsNodal) {x : ℕ} (hx : l.opposite x ≠ x) :
    l.labelBefore (l.next (l.opposite x)) = l.labelBefore x := by
  have hs : x ∈ l.slots := by
    by_contra h
    exact hx (opposite_apply_of_notMem hl h)
  rw [labelBefore_next]
  obtain ⟨y, hy, hxy⟩ := hl.exists_end hs
  have key {c : ℕ} (h : y.ends = [c]) : l.labelAfter (l.opposite x) = l.labelBefore x :=
    absurd (hl.opposite_eq_self hy (a := x) (by simpa [h, eq_comm] using hxy)) hx
  cases y with
  | edge p q =>
    obtain ⟨h₁, h₂⟩ := hl.opposite_edge hy
    obtain ⟨h₃, h₄⟩ := hl.edge_labels p q hy
    rcases List.mem_pair.1 hxy with rfl | rfl
    · rw [h₁, h₄]
    · rw [h₂, h₃]
  | closedIn | openIn | openOut => exact key rfl
  | _ => simp [ends] at hxy

/-- A set that the walk around a boundary circle does not leave contains the whole circle. -/
theorem rim_subset_of_walk (hl : l.IsNodal) {s y : ℕ} {S : Set ℕ}
    (h : ∀ x ∈ rim l.next l.opposite s, x ∈ S → l.next (l.opposite x) ∈ S)
    (hy : y ∈ rim l.next l.opposite s) (hyS : y ∈ S) : rim l.next l.opposite s ⊆ S := by
  have hT : l.next * l.opposite ∈ stabilizer (Perm ℕ) (rim l.next l.opposite s ∩ S) :=
    (mem_stabilizer_set_iff_smul_set_subset ((finite_rim hl s).subset Set.inter_subset_left)).2 (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨next_mem_rim_iff.2 hx.1, h x hx.1 hx.2⟩)
  exact fun x hx => ((mem_iff_of_sameCycle hT (SameCycle.trans (SameCycle.symm hy) hx)).1
    ⟨hy, hyS⟩).2

/-- **Entries and branes.** If the brane before an interval in `I` is not the brane before any
other open boundary, the interval is alone on its boundary circle if and only if it has this brane
on both sides. -/
theorem hasEntries_iff (hl : l.IsNodal) (hα : α.numClosed = 0) {I : Set (Fin α.numOpen)}
    (h : ∀ o ∈ I, ∀ e, Sum.elim α.src β.tgt e = α.src o → e = .inl o) :
    HasEntries l I ↔ ∀ o ∈ I, α.tgt o = α.src o := by
  constructor
  · intro H o ho
    obtain ⟨s, hs⟩ := hl.exists_hasEnd (.inl o)
    have hs' := hs.labels hl
    have h₁ : l.labelBefore (l.next s) = some (α.tgt o) := (labelBefore_next s).trans hs'.2
    have := rim_subset_of_walk hl (S := {x | l.labelBefore x = some (α.tgt o)}) (fun x hx hxS => ?_)
      (next_self_mem_rim (hs.opposite_eq_self hl)) h₁ self_mem_rim
    · exact Option.some_injective _ (this.symm.trans hs'.1)
    · by_cases hx' : l.opposite x = x
      · obtain rfl := H o ho s hs x hx hx'
        exact hx'.symm ▸ h₁
      · exact (labelBefore_walk hl hx').trans hxS
  · intro H o ho s hs x hx hx'
    have hs : l.HasEnd (.inl o) s := hs
    have hs' := hs.labels hl
    -- a boundary with this brane before it is the interval itself
    have key {x : ℕ} (hx : l.opposite x = x) (hb : l.labelBefore x = some (α.src o)) : x = s := by
      have hxs : x ∈ l.slots := by
        by_contra hn
        rw [labelBefore, labelAfter_eq_none_of_notMem] at hb
        · cases hb
        · exact fun h => hn (by simpa using hl.next_mem_slots h)
      obtain ⟨e, he⟩ := hl.exists_hasEnd_of_opposite hα hxs hx
      obtain rfl := h o ho e (Option.some_injective _ ((he.labels hl).1.symm.trans hb))
      exact hl.hasEnd_unique he hs
    refine key hx' (rim_subset_of_walk hl (S := {x | l.labelBefore x = some (α.src o)})
      (fun y _ hy => ?_) self_mem_rim hs'.1 hx)
    by_cases hy' : l.opposite y = y
    · obtain rfl := key hy' hy
      exact ((congrArg _ (congrArg _ hy')).trans (labelBefore_next y)).trans
        (hs'.2.trans (congrArg some (H o ho)))
    · exact (labelBefore_walk hl hy').trans hy

/-- A map of branes keeps the entries. -/
theorem hasEntries_mapBranes_iff {f : L → L'} {I : Set (Fin α.numOpen)} :
    HasEntries (l.mapBranes f) I ↔ HasEntries l I := by
  have h (o : Fin α.numOpen) (s : ℕ) : openIn o s ∈ l.mapBranes f ↔ openIn o s ∈ l := by
    refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    cases x <;> cases e
    exact hx
  have ho : (l.mapBranes f).opposite = l.opposite := oppositeEnd_map_mapBranes f l
  simp only [HasEntries, h, next_mapBranes, ho]

/-- A list is a surface if its branes fit and a map of branes makes it one. -/
theorem isNodal_of_mapBranes {f : L → L'} (h : (l.mapBranes f).IsNodal)
    (he : ∀ a b, edge a b ∈ l → l.labelAfter a = l.labelBefore b ∧ l.labelAfter b = l.labelBefore a)
    (hi : ∀ o a, openIn o a ∈ l →
      l.labelBefore a = some (α.src o) ∧ l.labelAfter a = some (α.tgt o))
    (ho : ∀ o a, openOut o a ∈ l →
      l.labelBefore a = some (β.tgt o) ∧ l.labelAfter a = some (β.src o)) : l.IsNodal :=
  ⟨slots_mapBranes f l ▸ h.nodup_slots,
  by
    have := h.ends_perm
    rw [slots_mapBranes] at this
    simpa [CellList.mapBranes, List.flatMap_map] using this,
  by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using h.annulus_perm,
  by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using h.closedIn_perm,
  by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using h.openIn_perm,
  by
    simpa [CellList.mapBranes, List.filterMap_map, Function.comp_def] using h.openOut_perm,
  fun w hw e => h.disc_ne_nil [] (List.mem_map.2 ⟨_, hw, by simp [e]⟩) rfl,
  fun c w hw e => h.annulus_ne_nil c [] (List.mem_map.2 ⟨_, hw, by simp [e]⟩) rfl,
  he,
  hi,
  ho,
  fun c a hw => by
    simpa [labelBefore_mapBranes, labelAfter_mapBranes] using
      h.closedIn_labels c a (List.mem_map.2 ⟨_, hw, rfl⟩),
  by
    simpa only [slots_mapBranes, labelAfter_mapBranes, closedInSlots_mapBranes, faceStep_mapBranes,
      Option.map_eq_none_iff] using h.closed_face,
  by
    simpa only [closedInSlots_mapBranes, faceStep_mapBranes] using h.closed_face_unique⟩

/-- A boundary type with colours on the ends of its intervals, beside the branes. -/
abbrev colourEnds (α : OpenClosedBoundary L) (s t : Fin α.numOpen → D) :
    OpenClosedBoundary (L × D) :=
  ⟨α.numClosed, α.numOpen, fun o => (α.src o, s o), fun o => (α.tgt o, t o)⟩

/-- A word with the colour `c a` on the corner after the slot `a`. -/
def colourWord (c : ℕ → D) (w : List (ℕ × Option L)) : List (ℕ × Option (L × D)) :=
  w.map fun x => (x.1, x.2.map (·, c x.1))

theorem lookup_colourWord (c : ℕ → D) (w : List (ℕ × Option L)) (a : ℕ) :
    (colourWord c w).lookup a = (w.lookup a).map (Option.map (·, c a)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [colourWord, List.map_cons, List.lookup_cons, List.lookup_cons]
    by_cases h : a == x.1
    · rw [h, LawfulBEq.eq_of_beq h]
      rfl
    · simp only [h]
      exact ih

/-- An item with the colour `c a` on the corner after the slot `a`. -/
def colourItem (c : ℕ → D) {W CI OI OO : Type} : CellItem L W CI OI OO → CellItem (L × D) W CI OI OO
  | freeDisc l => freeDisc (l, c 0)
  | disc w => disc (colourWord c w)
  | annulus i w => annulus i (colourWord c w)
  | edge a b => edge a b
  | closedIn i a => closedIn i a
  | openIn o a => openIn o a
  | openOut o a => openOut o a

variable {s t : Fin α.numOpen → D} {s' t' : Fin β.numOpen → D}

/-- A surface with the colour `c a` on the corner after the slot `a`. -/
def colourList (c : ℕ → D) (s t : Fin α.numOpen → D) (s' t' : Fin β.numOpen → D)
    (l : CellList α β) : CellList (colourEnds α s t) (colourEnds β s' t') :=
  l.map (colourItem c)

theorem mapBranes_colourList (c : ℕ → D) (l : CellList α β) :
    (colourList c s t s' t' l).mapBranes Prod.fst = l := by
  refine List.map_map.trans ((List.map_congr_left fun x _ => ?_).trans (List.map_id l))
  cases x <;> simp [colourItem, colourWord, Function.comp_def, Prod.map, CellItem.mapBranes]

theorem labelAfter_colourList (c : ℕ → D) (l : CellList α β) (a : ℕ) :
    (colourList c s t s' t' l).labelAfter a = (l.labelAfter a).map (·, c a) := by
  have h : (colourList c s t s' t' l).flatMap word = colourWord c (l.flatMap word) := by
    rw [colourList, List.flatMap_map, colourWord, List.map_flatMap]
    refine congrArg (fun f => List.flatMap f l) (funext fun x => ?_)
    cases x <;> rfl
  rw [labelAfter, h, lookup_colourWord, labelAfter]
  cases (l.flatMap word).lookup a <;> rfl

/-- Colours that fit along the free boundary make a surface. -/
theorem isNodal_colourList (hl : l.IsNodal) {c : ℕ → D}
    (hc : ∀ a, l.opposite (l.next a) ≠ l.next a → c (l.opposite (l.next a)) = c a)
    (hi : ∀ o a, openIn o a ∈ l → c (l.next.symm a) = s o ∧ c a = t o)
    (ho : ∀ o a, openOut o a ∈ l → c (l.next.symm a) = t' o ∧ c a = s' o) :
    (colourList c s t s' t' l).IsNodal := by
  have hm : (colourList c s t s' t' l).mapBranes Prod.fst = l := mapBranes_colourList c l
  have hA (a : ℕ) := labelAfter_colourList (s := s) (t := t) (s' := s') (t' := t') c l a
  have hB (a : ℕ) : (colourList c s t s' t' l).labelBefore a =
      (l.labelBefore a).map (·, c (l.next.symm a)) := by
    rw [labelBefore, (next_mapBranes Prod.fst _).symm.trans (congrArg CellList.next hm), hA,
      labelBefore]
  refine isNodal_of_mapBranes (f := Prod.fst) (hm.symm ▸ hl) (fun a b h => ?_) (fun o a h => ?_)
    fun o a h => ?_ <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 h <;> cases x <;> cases e
  · have key {a b : ℕ} (h : l.opposite b = a) (hn : a ≠ b) : c a = c (l.next.symm b) := by
      have := hc (l.next.symm b)
      rw [apply_symm_apply, h] at this
      exact this hn
    obtain ⟨h₁, h₂⟩ := hl.edge_labels a b hx
    obtain ⟨h₃, h₄⟩ := hl.opposite_edge hx
    have hn := ne_of_edge_mem hl hx
    rw [hA, hB, hA, hB, h₁, h₂, key h₄ hn, key h₃ hn.symm]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h₁, h₂⟩ := hl.openIn_labels o a hx
    rw [hA, hB, h₁, h₂, (hi o a hx).1, (hi o a hx).2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h₁, h₂⟩ := hl.openOut_labels o a hx
    rw [hA, hB, h₁, h₂, (ho o a hx).1, (ho o a hx).2]
    exact ⟨rfl, rfl⟩

/-- The corner after the slot `b` follows the one after `a` across an edge. -/
def Follows (l : CellList α β) (a b : ℕ) : Prop :=
  l.opposite (l.next a) = b ∧ b ≠ l.next a

/-- The corners before different open boundaries lie on different pieces of the free boundary. -/
theorem eq_of_mk_eq {a b : ℕ} (ha : l.opposite a = a) (hb : l.opposite b = b)
    (h : Quot.mk (Follows l) (l.next.symm a) = Quot.mk (Follows l) (l.next.symm b)) : a = b := by
  have hR : Equivalence (Relation.Join (Relation.ReflTransGen (Follows l))) :=
    Relation.equivalence_join_reflTransGen fun a b c h h' =>
      ⟨b, .refl, h.1.symm.trans h'.1 ▸ .refl⟩
  obtain ⟨c, h₁, h₂⟩ := hR.eqvGen_iff.1
    (Relation.EqvGen.mono (fun _ y h => ⟨y, .single h, .refl⟩) _ _ (Quot.eqvGen_exact h))
  have key {a : ℕ} (ha : l.opposite a = a)
      (h : Relation.ReflTransGen (Follows l) (l.next.symm a) c) : c = l.next.symm a := by
    obtain h | ⟨d, h, -⟩ := h.cases_head
    · exact h.symm
    · exact absurd h.1 (by simpa [ha] using h.2.symm)
  exact l.next.symm.injective ((key ha h₁).symm.trans (key hb h₂))

/-- **Every surface can be coloured** so that the corners before its open boundaries have different
colours, none of which is `none`. -/
theorem exists_colouring (hl : l.IsNodal) : ∃ (D : Type) (s t : Fin α.numOpen → Option D)
    (s' t' : Fin β.numOpen → Option D) (l' : CellList (colourEnds α s t) (colourEnds β s' t')),
    l'.IsNodal ∧ l'.mapBranes Prod.fst = l ∧ (Sum.elim s t').Injective ∧
      ∀ e, Sum.elim s t' e ≠ none := by
  choose f hf using hl.exists_hasEnd
  let c : ℕ → Option (Quot (Follows l)) := fun a => some (Quot.mk _ a)
  refine ⟨Quot (Follows l), fun o => c (l.next.symm (f (.inl o))), fun o => c (f (.inl o)),
    fun o => c (f (.inr o)), fun o => c (l.next.symm (f (.inr o))), colourList c _ _ _ _ l,
    isNodal_colourList hl (fun a h => ?_) (fun o a h => ?_) fun o a h => ?_,
    mapBranes_colourList c l, fun e e' h => ?_, fun e => ?_⟩
  · exact congrArg some (Quot.sound ⟨rfl, h⟩).symm
  · obtain rfl := hl.hasEnd_unique (e := .inl o) h (hf _)
    exact ⟨rfl, rfl⟩
  · obtain rfl := hl.hasEnd_unique (e := .inr o) h (hf _)
    exact ⟨rfl, rfl⟩
  · have h' : c (l.next.symm (f e)) = c (l.next.symm (f e')) := by
      cases e <;> cases e' <;> exact h
    have := eq_of_mk_eq ((hf e).opposite_eq_self hl) ((hf e').opposite_eq_self hl)
      (Option.some_injective _ h')
    exact (hf e).eq (this ▸ hf e') hl
  · cases e <;> exact Option.some_ne_none _

end FurtherNotions.CircleCap
