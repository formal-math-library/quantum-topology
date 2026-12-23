/-
Lists with the same items up to orientation.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Transport
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Reading
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Rims

/-!
# Lists with the same items

A disc may be listed from any of its slots and an edge in two directions.  If two lists have the
same items in this sense, or differ by the numbers of their slots, they present the same surfaces.

## Main definitions

* `FurtherNotions.SurfaceStrata.SameItems`: lists with the same items up to order and orientation.

## Main results

* `FurtherNotions.SurfaceStrata.Presents.of_sameItems`: they present the same surfaces.
* `FurtherNotions.SurfaceStrata.Presents.map`: slots with other numbers.
* `FurtherNotions.SurfaceStrata.SameItems.turns`: the relations between cells that lead from one such
  list to the other.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Function Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

section Multisets

variable {I X Y : Type*} {r : X → Y → Prop}

theorem exists_forall₂ {g : List X} {m : Multiset Y} (h : Multiset.Rel r g m) :
    ∃ g' : List Y, List.Forall₂ r g g' ∧ (g' : Multiset Y) = m := by
  induction g generalizing m with
  | nil => exact ⟨[], .nil, (Multiset.rel_zero_left.1 h).symm⟩
  | cons x g ih =>
    obtain ⟨y, m', hxy, hm, rfl⟩ := Multiset.rel_cons_left.1 (Multiset.cons_coe x g ▸ h)
    obtain ⟨g', hg, rfl⟩ := ih hm
    exact ⟨y :: g', .cons hxy hg, rfl⟩

theorem rel_sum {s : Finset I} {F : I → Multiset X} {G : I → Multiset Y}
    (h : ∀ i ∈ s, Multiset.Rel r (F i) (G i)) : Multiset.Rel r (∑ i ∈ s, F i) (∑ i ∈ s, G i) :=
  Multiset.rel_join (Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on h))

theorem exists_of_rel_sum {s : Finset I} {F : I → Multiset X} {m : Multiset Y}
    (h : Multiset.Rel r (∑ i ∈ s, F i) m) :
    ∃ G : I → Multiset Y, (∀ i ∈ s, Multiset.Rel r (F i) (G i)) ∧ m = ∑ i ∈ s, G i := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => exact ⟨0, by simp, Multiset.rel_zero_left.1 h⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := Multiset.rel_add_left.1 h
    obtain ⟨G, hG, rfl⟩ := ih hb
    have hu (j) (hj : j ∈ s) : update G i a j = G j := update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    refine ⟨update G i a, fun j hj => ?_, ?_⟩
    · obtain rfl | hj := Finset.mem_insert.1 hj
      · rwa [update_self]
      · exact hu j hj ▸ hG j hj
    · rw [Finset.sum_insert hi, update_self, Finset.sum_congr rfl hu]

end Multisets

/-- Items that differ by a rotation of a disc or by the direction of an edge. -/
inductive SameItem {L : Type*} {W CI OI OO : Type} :
    CellItem L W CI OI OO → CellItem L W CI OI OO → Prop
  | refl (x) : SameItem x x
  | disc {w w'} (h : w ~r w') : SameItem (.disc w) (.disc w')
  | edge (a b) : SameItem (.edge a b) (.edge b a)

variable {L : Type*} {α β : OpenClosedBoundary L} {l l' : CellList α β}

/-- The lists have the same items up to order and orientation. -/
def SameItems (l l' : CellList α β) : Prop := Multiset.Rel SameItem (.ofList l) (.ofList l')

theorem SameItem.sameItems {x y} (h : SameItem x y) (pre post : CellList α β) :
    SameItems (pre ++ x :: post) (pre ++ y :: post) := by
  have hr (m : CellList α β) : Multiset.Rel SameItem (.ofList m) (.ofList m) :=
    Multiset.rel_refl_of_refl_on fun x _ => .refl x
  rw [SameItems, ← Multiset.coe_add, ← Multiset.coe_add]
  exact (hr pre).add (.cons h (hr post))

theorem sameItems_of_perm (h : l.Perm l') : SameItems l l' := by
  rw [SameItems, Multiset.coe_eq_coe.2 h]
  exact Multiset.rel_refl_of_refl_on fun x _ => .refl x

theorem sameItems_of_forall₂ (h : List.Forall₂ SameItem l l') : SameItems l l' := by
  induction h with
  | nil => exact .zero
  | cons h _ ih => exact .cons h ih

theorem SameItems.slots_perm (h : SameItems l l') : l.slots.Perm l'.slots := by
  obtain ⟨m, hm, hl⟩ := exists_forall₂ h
  refine .trans (.map _ ?_) (((Multiset.coe_eq_coe.1 hl).flatMap_right _).map _)
  clear h hl
  induction hm with
  | nil => rfl
  | cons h _ ih =>
    refine .append ?_ ih
    cases h with
    | refl | edge => rfl
    | disc h => exact h.perm

section Turns

/-- A change of orientation that does not rename the slots. -/
def Turns (l l' : CellList α β) : Prop := (∃ c : ℤ, CellRelation 0 l c l') ∧ SameItems l l'

theorem SameItem.turns {x y} (h : SameItem x y) (pre post : CellList α β) :
    Relation.ReflTransGen Turns (pre ++ x :: post) (pre ++ y :: post) := by
  cases h with
  | refl => exact .refl
  | edge a b => exact .single ⟨⟨_, .reverse pre post a b⟩, (SameItem.edge a b).sameItems ..⟩
  | @disc w w' h =>
    obtain ⟨n, rfl⟩ := h
    induction n generalizing w with
    | zero => rw [List.rotate_zero]
    | succ n ih =>
      match w with
      | [] => rw [List.rotate_nil]
      | q :: t =>
        rw [List.rotate_cons_succ]
        exact .head ⟨⟨_, .rotate pre post q t⟩,
          (SameItem.disc (List.isRotated_append (l := [q]))).sameItems ..⟩ ih

/-- Lists with the same items are related by changes of orientation. -/
theorem SameItems.turns (h : SameItems l l') : Relation.ReflTransGen Turns l l' := by
  obtain ⟨g, hg, hp⟩ := exists_forall₂ h
  have h1 (pre : CellList α β) : Relation.ReflTransGen Turns (pre ++ l) (pre ++ g) := by
    clear h hp
    induction hg generalizing pre with
    | nil => exact .refl
    | @cons x y _ _ hx _ ih => exact (hx.turns ..).trans (by simpa using ih (pre ++ [y]))
  have h2 (pre : CellList α β) : Relation.ReflTransGen Turns (pre ++ g) (pre ++ l') := by
    replace hp := Multiset.coe_eq_coe.1 hp
    clear h hg h1
    induction hp generalizing pre with
    | nil => exact .refl
    | cons x _ ih => simpa using ih (pre ++ [x])
    | swap x y g =>
      exact .single ⟨⟨_, .exchange ..⟩, sameItems_of_perm ((List.Perm.swap ..).append_left _)⟩
    | trans _ _ ih ih' => exact (ih pre).trans (ih' pre)
  exact (h1 []).trans (h2 [])

end Turns

section Joins

variable {x y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
  {a b : ℕ}

theorem Joins.of_sameItem (h : Joins x a b) (hx : SameItem x y) : Joins y a b := by
  cases hx with
  | refl => exact h
  | disc => simp [Joins] at h
  | edge => exact h.symm.imp (by simp +contextual) (by simp +contextual)

theorem Joins.sameItem (h : Joins x a b) (h' : Joins y a b) : SameItem x y := by
  obtain rfl | rfl := h <;> obtain rfl | rfl := h'
  exacts [.refl _, .edge .., .edge .., .refl _]

theorem Joins.map (h : Joins x a b) (f : ℕ → ℕ) : Joins (x.mapSlots f) (f a) (f b) :=
  h.imp (congrArg _) (congrArg _)

end Joins

variable {S : BorderedNodalSurface α β} {slot : Special S → ℕ} {brane : Fin S.holes → Circle → L}
  {i : Fin S.holes} {g g' : CellList α β}

/-- The items of a component with other orientations.  If an exceptional annulus is rotated, they
are those of its other hole. -/
theorem Describes.exists_of_forall₂ (h : Describes S slot brane i g)
    (hg : List.Forall₂ SameItem g g') :
    ∃ j, S.coords.point j ∈ connectedComponent (S.coords.point i) ∧
      Describes S slot brane j g' := by
  cases h with
  | freeDisc h hw =>
    obtain _ | ⟨⟨⟩, ⟨⟩⟩ := hg
    exact ⟨i, mem_connectedComponent, .freeDisc h hw⟩
  | @disc _ _ s w h hw =>
    obtain _ | ⟨_ | ⟨n, rfl⟩, ⟨⟩⟩ := hg
    · exact ⟨i, mem_connectedComponent, .disc h hw⟩
    · obtain ⟨ζ', hw'⟩ := hw.rotate ⟨n, rfl⟩
      obtain ⟨t, u, e⟩ := List.exists_cons_of_ne_nil (l := (s :: w).rotate n) (by simp)
      rw [e] at hw'
      rw [← List.map_rotate, e]
      exact ⟨i, mem_connectedComponent, .disc h hw'⟩
  | annulus h hw hs =>
    obtain _ | ⟨⟨⟩, ⟨⟩⟩ := hg
    exact ⟨i, mem_connectedComponent, .annulus h hw hs⟩
  | freeAnnulus h hw hζ hx =>
    obtain _ | ⟨⟨⟩, _ | ⟨hx', _ | ⟨_ | hd, ⟨⟩⟩⟩⟩ := hg
    · exact ⟨i, mem_connectedComponent, .freeAnnulus h hw hζ (hx.of_sameItem hx')⟩
    · rw [← List.isRotated_singleton_iff'.1 hd]
      exact ⟨i, mem_connectedComponent, .freeAnnulus h hw hζ (hx.of_sameItem hx')⟩
  | exceptional h hij hj hx =>
    obtain _ | ⟨_ | hd, _ | ⟨hx', ⟨⟩⟩⟩ := hg
    · exact ⟨i, mem_connectedComponent, .exceptional h hij hj (hx.of_sameItem hx')⟩
    · obtain rfl | rfl : _ = [_, _] ∨ _ = [_, _] := by
        simpa [List.cyclicPermutations] using List.mem_cyclicPermutations_iff.2 hd.symm
      · exact ⟨i, mem_connectedComponent, .exceptional h hij hj (hx.of_sameItem hx')⟩
      · exact ⟨_, hj, .exceptional (isExceptionalAnnulus_of_mem h (connectedComponent_eq hj).symm)
          hij.symm (connectedComponent_eq hj ▸ mem_connectedComponent) (hx.of_sameItem hx').symm⟩

/-- **Lists with the same items** present the same surfaces. -/
theorem Presents.of_sameItems (h : Presents S l) (hl : SameItems l l') : Presents S l' := by
  obtain ⟨R⟩ := h
  have hn := hl.slots_perm.nodup R.nodup
  rw [SameItems, R.eq_sum, add_assoc, add_assoc] at hl
  obtain ⟨_, _, h1, h, e⟩ := Multiset.rel_add_left.1 hl
  obtain ⟨_, _, h2, ho, rfl⟩ := Multiset.rel_add_left.1 h
  obtain ⟨G, hG, rfl⟩ := exists_of_rel_sum h1
  obtain ⟨K, hK, rfl⟩ := exists_of_rel_sum h2
  have hE (k) : ∃ x, SameItem (R.edge k) x ∧ K k = {x} := by
    obtain ⟨x, m, hx, hm, e⟩ := Multiset.rel_cons_left.1 (hK k (Finset.mem_univ k))
    exact ⟨x, hx, e.trans (congrArg _ (Multiset.rel_zero_left.1 hm))⟩
  choose edge hedge hK using hE
  have hJ (i) (hi : i ∈ R.hole) : ∃ j g, S.coords.point j ∈ connectedComponent (S.coords.point i) ∧
      Describes S R.slot R.brane j g ∧ G i = .ofList g := by
    obtain ⟨g, hg, e⟩ := exists_forall₂ (hG i hi)
    obtain ⟨j, hj, hd⟩ := (R.describes i hi).exists_of_forall₂ hg
    exact ⟨j, g, hj, hd, e.symm⟩
  choose! j g hj hd hG using hJ
  have hinj : InjOn j R.hole := fun i hi i' hi' e => (R.existsUnique_hole _).unique
    ⟨hi, connectedComponent_eq (hj i hi) ▸ mem_connectedComponent⟩
    ⟨hi', e ▸ connectedComponent_eq (hj i' hi') ▸ mem_connectedComponent⟩
  let items (k : Fin S.holes) : CellList α β :=
    extend (R.hole.restrict j) (R.hole.restrict g) (fun _ => []) k
  have hitems (i) (hi : i ∈ R.hole) : items (j i) = g i :=
    (injOn_iff_injective.1 hinj).extend_apply _ _ ⟨i, hi⟩
  have ho := Multiset.rel_eq.1 (ho.mono fun x hx y _ h => show x = y by
    have hx : (∃ o, .openIn o (R.slot (.inl o)) = x) ∨
        ∃ o, .openOut o (R.slot (.inr (.inl o))) = x := by
      simpa [Multiset.mem_sum, eq_comm] using hx
    obtain ⟨o, rfl⟩ | ⟨o, rfl⟩ := hx <;> cases h <;> rfl)
  exact ⟨{
    slot := R.slot
    brane := R.brane
    hole := R.hole.image j
    items := items
    edge := edge
    nodup := hn
    after := R.after
    existsUnique_hole := fun x => by
      obtain ⟨i, ⟨hi, hx⟩, hu⟩ := R.existsUnique_hole x
      refine ⟨j i, ⟨Finset.mem_image_of_mem j hi, connectedComponent_eq hx ▸ hj i hi⟩, ?_⟩
      rintro _ ⟨hk, hkx⟩
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hk
      exact congrArg j (hu i' ⟨hi', (connectedComponent_eq hkx).trans
        (connectedComponent_eq (hj i' hi')).symm ▸ mem_connectedComponent⟩)
    describes := fun k hk => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      exact hitems i hi ▸ hd i hi
    joins := fun k => (R.joins k).of_sameItem (hedge k)
    eq_sum := by
      rw [Finset.sum_image hinj, Finset.sum_congr rfl fun i hi => congrArg _ (hitems i hi), e, ← ho,
        Finset.sum_congr rfl hG, Finset.sum_congr rfl fun k _ => hK k, add_assoc, add_assoc] }⟩

theorem Describes.map (h : Describes S slot brane i g) (f : ℕ → ℕ) :
    Describes S (f ∘ slot) brane i (g.map (.mapSlots f)) := by
  have hl (w : List (Special S)) : w.map (letter S (f ∘ slot) brane) =
      (w.map (letter S slot brane)).map (Prod.map f id) := by
    rw [List.map_map]
    rfl
  cases h with
  | freeDisc h hw => exact .freeDisc h hw
  | disc h hw =>
    have := Describes.disc (slot := f ∘ slot) (brane := brane) h hw
    rwa [hl] at this
  | annulus h hw hs =>
    have := Describes.annulus (slot := f ∘ slot) (brane := brane) h hw hs
    rwa [hl] at this
  | freeAnnulus h hw hζ hx =>
    have := Describes.freeAnnulus (slot := f ∘ slot) (brane := brane) h hw hζ (hx.map f)
    rwa [hl] at this
  | exceptional h hij hj hx => exact .exceptional h hij hj (hx.map f)

/-- The list with other numbers for the slots is read off the same surface. -/
def Reading.map (R : Reading S l) (f : Equiv.Perm ℕ) : Reading S (l.map (.mapSlots f)) where
  slot := f ∘ R.slot
  brane := R.brane
  hole := R.hole
  items i := (R.items i).map (.mapSlots f)
  edge k := (R.edge k).mapSlots f
  nodup := by
    have := R.nodup.map f.injective
    simpa [CellList.slots, List.map_flatMap, List.flatMap_map, CellItem.word_mapSlots,
      comp_def] using this
  after := R.after
  existsUnique_hole := R.existsUnique_hole
  describes i hi := (R.describes i hi).map f
  joins k := (R.joins k).map f
  eq_sum := by
    have := congrArg (Multiset.mapAddMonoidHom (CellItem.mapSlots f)) R.eq_sum
    simp only [map_add, map_sum] at this
    exact this

/-- **Slots with other numbers** present the same surfaces. -/
theorem Presents.map (h : Presents S l) (f : Equiv.Perm ℕ) : Presents S (l.map (.mapSlots f)) :=
  Nonempty.map (·.map f) h

end FurtherNotions.SurfaceStrata
