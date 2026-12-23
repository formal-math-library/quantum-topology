/-
The items of a list that is read off a surface.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Composite
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Setting

/-!
# Reading a list off a surface

A list that is read off a surface has one group of items for each component, one edge for each node
and one item for each marked open boundary.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Function Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {α β : OpenClosedBoundary L} {S : BorderedNodalSurface α β}
  {l : CellList α β}

section Words

variable {i : Fin S.holes} {ζ : Circle} {w : List (Special S)} {slot : Special S → ℕ}
  {brane : Fin S.holes → Circle → L} {g : CellList α β}

theorem IsRim.nodup (h : IsRim S i ζ w) : w.Nodup :=
  h.1.imp fun h' e => (e ▸ h').false

theorem sum_singleton {X Y : Type*} (F : Finset X) (f : X → Y) :
    ∑ x ∈ F, ({f x} : Multiset Y) = F.val.map f := by
  rw [Finset.sum, ← Multiset.sum_map_singleton (F.val.map f), Multiset.map_map]
  rfl

/-- The numbers of the special points on a boundary circle. -/
theorem IsRim.coe_map (h : IsRim S i ζ w) (slot : Special S → ℕ) :
    (w.map slot : Multiset ℕ) = ∑ s with (place S s).1 = i, {slot s} := by
  have hw : (w : Multiset (Special S)) = (Finset.univ.filter fun s => (place S s).1 = i).val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 h.nodup) (Finset.nodup _)).2 fun s => by simp [h.2]
  rw [← Multiset.map_coe, hw, sum_singleton]

/-- The special points of a component lie on one boundary circle. -/
theorem Describes.place_eq (h : Describes S slot brane i g) {s : Special S}
    (hs : S.coords.point (place S s).1 ∈ connectedComponent (S.coords.point i)) :
    (place S s).1 = i := by
  have hc {c ζ} (h : IsCutEnd S c i ζ) : (place S s).1 = i :=
    ((h.1 _).1 hs).resolve_right fun e => S.special_not_closed s ⟨c, e.symm⟩
  cases h with
  | freeDisc h => exact h.2 _ hs
  | disc h => exact h.2 _ hs
  | annulus h => exact hc h
  | freeAnnulus h => exact hc h
  | exceptional h => exact absurd rfl ((h.2.2 _ hs).2 s)

/-- The chosen hole of a component is a free boundary. -/
theorem Describes.notMem_closedOut (h : Describes S slot brane i g) : i ∉ range S.closedOut := by
  obtain ⟨j, hj, hi⟩ := exists_free_hole S (S.coords.point i)
  have hc {c ζ} (h : IsCutEnd S c i ζ) : i ∉ range S.closedOut := by
    obtain rfl | rfl := (h.1 j).1 hi
    exacts [hj, absurd ⟨c, rfl⟩ hj]
  cases h with
  | freeDisc h | disc h => exact h.2 j hi ▸ hj
  | annulus h | freeAnnulus h => exact hc h
  | exceptional h => exact (h.2.2 i mem_connectedComponent).1

theorem Joins.coe_ends {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
    (Fin β.numOpen)} {a b : ℕ} (h : Joins x a b) : (x.ends : Multiset ℕ) = {a, b} := by
  obtain rfl | rfl := h
  · rfl
  · exact Multiset.pair_comm b a

/-- The slots of a component are its special points and the ends of its own edge. -/
theorem Describes.coe_slots (h : Describes S slot brane i g) : (g.slots : Multiset ℕ) =
    (g.flatMap CellItem.ends : Multiset ℕ) + ∑ s with (place S s).1 = i, {slot s} := by
  have hl (w : List (Special S)) : (w.map (letter S slot brane)).map Prod.fst = w.map slot := by
    simp [letter]
  cases h with
  | freeDisc h hw => exact (hw.coe_map slot).trans (zero_add _).symm
  | disc h hw =>
    rw [← hw.coe_map, ← hl]
    simp [CellList.slots, CellItem.word, CellItem.ends]
  | annulus h hw =>
    rw [← hw.coe_map, ← hl]
    simp [CellList.slots, CellItem.word, CellItem.ends]
  | freeAnnulus h hw hζ hx =>
    rw [← hw.coe_map, ← hl]
    obtain rfl | rfl := hx
    · exact Multiset.coe_eq_coe.2 (by
        simp [CellList.slots, CellItem.word, CellItem.ends])
    · exact Multiset.coe_eq_coe.2 (by
        simpa [CellList.slots, CellItem.word, CellItem.ends] using
          ((List.perm_append_singleton ..).cons _).trans (.swap ..))
  | exceptional h hij hj hx =>
    have h0 : ∑ s with (place S s).1 = i, ({slot s} : Multiset ℕ) = 0 :=
      Finset.sum_eq_zero fun s hs => absurd (Finset.mem_filter.1 hs).2
        ((h.2.2 i mem_connectedComponent).2 s)
    rw [h0, add_zero]
    obtain rfl | rfl := hx
    · rfl
    · exact Multiset.pair_comm ..

/-- The items of a component are discs, annuli and edges with branes at all slots. -/
theorem Describes.of_mem (h : Describes S slot brane i g) {x} (hx : x ∈ g) :
    x.openInIndex = none ∧ x.openOutIndex = none ∧ (∀ p ∈ x.word, p.2 ≠ none) ∧
      x ≠ .disc [] ∧ ∀ c, x ≠ .annulus c [] := by
  have hl (w : List (Special S)) : ∀ p ∈ w.map (letter S slot brane), p.2 ≠ none :=
    List.forall_mem_map.2 fun _ _ => Option.some_ne_none _
  cases h with
  | freeDisc =>
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨rfl, rfl, hl [], nofun, nofun⟩
  | disc | annulus =>
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨rfl, rfl, hl _, nofun, nofun⟩
  | freeAnnulus _ _ _ h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain rfl | rfl := h <;> obtain rfl | rfl | rfl := hx <;>
      refine ⟨rfl, rfl, ?_, nofun, nofun⟩
    exacts [List.forall_mem_cons.2 ⟨Option.some_ne_none _, hl _⟩, hl [], by simp [CellItem.word],
      List.forall_mem_cons.2 ⟨Option.some_ne_none _, hl _⟩, hl [], by simp [CellItem.word]]
  | exceptional _ _ _ h =>
    obtain rfl | rfl := h <;> obtain rfl | rfl := List.mem_pair.1 hx <;>
      exact ⟨rfl, rfl, by simp [CellItem.word], nofun, nofun⟩

end Words

namespace Reading

variable (R : Reading S l)

/-- What is collected from the items of the list is collected from the components, the nodes and the
marked boundaries. -/
theorem coe_flatMap {X : Type*} (f : CellItem L (Fin β.numClosed) (Fin α.numClosed)
      (Fin α.numOpen) (Fin β.numOpen) → List X) :
    (l.flatMap f : Multiset X) = ∑ i ∈ R.hole, ((R.items i).flatMap f : Multiset X) +
      ∑ k, (f (R.edge k) : Multiset X) + ∑ o, (f (.openIn o (R.slot (.inl o))) : Multiset X) +
      ∑ o, (f (.openOut o (R.slot (.inr (.inl o)))) : Multiset X) := by
  let F : Multiset (CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)) →+ Multiset X :=
    ⟨⟨fun m => m.bind fun a => (f a : Multiset X), Multiset.zero_bind _⟩,
      fun s t => Multiset.add_bind s t _⟩
  have := congrArg F R.eq_sum
  simp only [map_add, map_sum] at this
  simpa [F] using this

theorem mem_iff {x} : x ∈ l ↔ (∃ i ∈ R.hole, x ∈ R.items i) ∨ (∃ k, R.edge k = x) ∨
    (∃ o, .openIn o (R.slot (.inl o)) = x) ∨ ∃ o, .openOut o (R.slot (.inr (.inl o))) = x := by
  rw [← Multiset.mem_coe, R.eq_sum]
  simp [Multiset.mem_sum, or_assoc, eq_comm]

/-- The chosen hole of a component with special points is the one where they lie. -/
theorem place_mem_hole (s : Special S) : (place S s).1 ∈ R.hole := by
  obtain ⟨i, ⟨hi, hs⟩, -⟩ := R.existsUnique_hole (S.coords.point (place S s).1)
  rwa [(R.describes i hi).place_eq (connectedComponent_eq hs ▸ mem_connectedComponent)]

/-- The slots of the list are the special points and the ends of the edges that belong to one
component. -/
theorem coe_slots : (l.slots : Multiset ℕ) =
    ∑ i ∈ R.hole, ((R.items i).flatMap CellItem.ends : Multiset ℕ) + ∑ s, {R.slot s} := by
  have h (k) : (R.edge k).word = [] := by obtain h | h := R.joins k <;> simp [h, CellItem.word]
  have hs : l.slots = l.flatMap fun x => x.word.map Prod.fst := List.map_flatMap ..
  rw [hs, R.coe_flatMap, ← Finset.sum_fiberwise_of_maps_to fun s _ => R.place_mem_hole s,
    ← Finset.sum_add_distrib]
  refine .trans ?_ (Finset.sum_congr rfl fun i hi =>
    (congrArg _ (List.map_flatMap ..).symm).trans (R.describes i hi).coe_slots)
  have h0 {X : Type _} [Fintype X] : ∑ _ : X, ((List.map Prod.fst ([] : List (ℕ × Option L))) :
      Multiset ℕ) = 0 := Finset.sum_const_zero
  simp only [h]
  exact (congrArg₂ _ (congrArg₂ _ (congrArg _ h0) h0) h0).trans (by simp only [add_zero])

include R in
/-- Every slot is met by one edge or boundary. -/
theorem ends_perm : (l.flatMap CellItem.ends).Perm l.slots := by
  rw [← Multiset.coe_eq_coe, R.coe_slots, R.coe_flatMap, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun k _ => (R.joins k).coe_ends]
  simp only [Fintype.sum_bool, CellItem.ends, Multiset.coe_singleton, Multiset.insert_eq_cons,
    ← Multiset.singleton_add]
  abel

include R in
theorem injective_slot : Injective R.slot := by
  have h : (∑ s, {R.slot s} : Multiset ℕ).Nodup :=
    Multiset.nodup_of_le (Multiset.le_add_left _ _) (R.coe_slots ▸ Multiset.coe_nodup.2 R.nodup)
  rw [sum_singleton] at h
  exact fun s t e => Multiset.inj_on_of_nodup_map h s (Finset.mem_univ s) t (Finset.mem_univ t) e

theorem eq_slot_openIn {o a} (h : .openIn o a ∈ l) : R.slot (.inl o) = a := by
  obtain ⟨i, hi, h⟩ | ⟨k, h⟩ | ⟨o', h⟩ | ⟨o', h⟩ := R.mem_iff.1 h
  · exact nomatch ((R.describes i hi).of_mem h).1
  · obtain h' | h' := R.joins k <;> exact nomatch h.symm.trans h'
  · obtain ⟨rfl, rfl⟩ := CellItem.openIn.inj h
    rfl
  · cases h

theorem eq_slot_openOut {o a} (h : .openOut o a ∈ l) : R.slot (.inr (.inl o)) = a := by
  obtain ⟨i, hi, h⟩ | ⟨k, h⟩ | ⟨o', h⟩ | ⟨o', h⟩ := R.mem_iff.1 h
  · exact nomatch ((R.describes i hi).of_mem h).2.1
  · obtain h' | h' := R.joins k <;> exact nomatch h.symm.trans h'
  · cases h
  · obtain ⟨rfl, rfl⟩ := CellItem.openOut.inj h
    rfl

end Reading

end FurtherNotions.SurfaceStrata
