/-
Rims of cells, and the relations between cells.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.MergeAt
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Invariant

/-!
# Rims of cells

The open boundaries of a cell that are alone on their boundary circles do not depend on the
representative of the cell.

## Main definitions

* `FurtherNotions.CircleCap.HasRims`: the outgoing open boundaries in a set are rims.

## Main results

* `FurtherNotions.CircleCap.hasRims_relation_iff`: related cells have the same rims.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList Equiv Perm List

variable {L : Type u} {α β : OpenClosedBoundary L} {l l' : CellList α β} {J : Set (Fin β.numOpen)}
  {p q : ℕ}

/-- The slots of the outgoing open boundaries in a set. -/
def outSlots (l : CellList α β) (J : Set (Fin β.numOpen)) : Set ℕ := {s | ∃ o ∈ J, openOut o s ∈ l}

/-- The outgoing open boundaries in `J` are alone on their boundary circles, and each component of
the surface has a corner on another circle. -/
def HasRims (l : CellList α β) (J : Set (Fin β.numOpen)) : Prop :=
  IsRims l.next l.opposite (outSlots l J)

/-- A product of cycles fixes what is on none of them. -/
private theorem prod_formPerm_eq_self_aux {x : ℕ} (w : List (List ℕ)) (h : ∀ v ∈ w, x ∉ v) :
    (w.map formPerm).prod x = x := by
  induction w with
  | nil => simp
  | cons v w ih =>
    rw [List.map_cons, List.prod_cons, Perm.mul_apply,
      ih fun u hu => h u (List.mem_cons_of_mem _ hu),
      formPerm_apply_of_notMem (h v List.mem_cons_self)]

/-- A product of disjoint cycles on one of them. -/
private theorem prod_formPerm_eq_aux {x : ℕ} {v : List ℕ} (w : List (List ℕ))
    (hw : w.flatten.Nodup) (hv : v ∈ w) (hx : x ∈ v) :
    (w.map formPerm).prod x = formPerm v x := by
  induction w with
  | nil => simp at hv
  | cons u w ih =>
    rw [List.flatten_cons, List.nodup_append] at hw
    obtain ⟨-, hw, hd⟩ := hw
    rw [List.map_cons, List.prod_cons, Perm.mul_apply]
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [prod_formPerm_eq_self_aux w fun t ht h =>
        hd x hx x (List.mem_flatten.2 ⟨t, ht, h⟩) rfl]
    · rw [ih hw hv]
      exact formPerm_apply_of_notMem fun h =>
        hd _ h _ (List.mem_flatten.2 ⟨v, hv, formPerm_apply_mem_of_mem hx⟩) rfl

/-- The opposite of a slot that is no end is the slot. -/
private theorem opposite_eq_self_of_notMem_aux {x : ℕ} (hx : ∀ y ∈ l, x ∉ y.ends) :
    l.opposite x = x := by
  rw [CellList.opposite_eq]
  refine prod_formPerm_eq_self_aux _ fun v hv => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
  exact hx y hy

/-- The opposite of an end of an item. -/
private theorem opposite_eq_formPerm_aux (hl : l.IsNodal)
    {y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hy : y ∈ l) {x : ℕ} (hx : x ∈ y.ends) : l.opposite x = formPerm y.ends x := by
  rw [CellList.opposite_eq]
  exact prod_formPerm_eq_aux _ hl.nodup_ends (List.mem_map_of_mem hy) hx

/-- The opposite of the only end of an item. -/
private theorem opposite_eq_self_aux (hl : l.IsNodal)
    {y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hy : y ∈ l) {x : ℕ} (h : y.ends = [x]) : l.opposite x = x :=
  (opposite_eq_formPerm_aux (x := x) hl hy (by simp [h])).trans (by simp [h])

/-- The two ends of an edge are opposite. -/
private theorem opposite_edge_aux (hl : l.IsNodal) (h : edge p q ∈ l) :
    l.opposite p = q ∧ l.opposite q = p :=
  ⟨(opposite_eq_formPerm_aux (x := p) hl h (by simp [ends])).trans (by simp [ends]),
    (opposite_eq_formPerm_aux (x := q) hl h (by simp [ends])).trans (by simp [ends])⟩

/-- A slot has a boundary or an edge. -/
theorem opposite_cases (hl : l.IsNodal) (x : ℕ) : l.opposite x = x ∨
    edge x (l.opposite x) ∈ l ∨ edge (l.opposite x) x ∈ l := by
  by_cases hx : ∃ y ∈ l, x ∈ y.ends
  · obtain ⟨y, hy, hxy⟩ := hx
    cases y with
    | edge a b =>
      obtain ⟨h₁, h₂⟩ := opposite_edge_aux hl hy
      rcases mem_pair.1 hxy with rfl | rfl
      · exact .inr (.inl (h₁ ▸ hy))
      · exact .inr (.inr (h₂ ▸ hy))
    | freeDisc c => simp [ends] at hxy
    | disc w => simp [ends] at hxy
    | annulus c w => simp [ends] at hxy
    | closedIn c a => exact .inl (mem_singleton.1 hxy ▸ opposite_eq_self_aux hl hy rfl)
    | openIn c a => exact .inl (mem_singleton.1 hxy ▸ opposite_eq_self_aux hl hy rfl)
    | openOut c a => exact .inl (mem_singleton.1 hxy ▸ opposite_eq_self_aux hl hy rfl)
  · exact .inl (opposite_eq_self_of_notMem_aux fun y hy h => hx ⟨y, hy, h⟩)

/-- Taking the opposite slot twice. -/
private theorem opposite_opposite_aux (hl : l.IsNodal) (x : ℕ) :
    l.opposite (l.opposite x) = x := by
  rcases opposite_cases hl x with h | h | h
  · rw [h, h]
  · exact (opposite_edge_aux hl h).2
  · exact (opposite_edge_aux hl h).1

/-- Outgoing open boundaries have no edge. -/
theorem opposite_outSlots (hl : l.IsNodal) {s : ℕ} (hs : s ∈ outSlots l J) :
    l.opposite s = s := by
  obtain ⟨o, -, h⟩ := hs
  exact opposite_eq_self_aux hl h rfl

/-- The condition for rims in terms of the slots of the surface. -/
theorem hasRims_iff (hl : l.IsNodal) : HasRims l J ↔
    (∀ k ∈ J, ∀ s, openOut k s ∈ l → ∀ x ∈ rim l.next l.opposite s, l.opposite x = x → x = s) ∧
      ∀ x ∈ l.slots, ∃ g ∈ Subgroup.closure {l.next, l.opposite}, ∀ k ∈ J, ∀ s, openOut k s ∈ l →
        g x ∉ rim l.next l.opposite s := by
  constructor
  · exact fun h => ⟨fun k hk s hs => h.eq_of_opposite s ⟨k, hk, hs⟩, fun x _ =>
      (h.exists_corner x).imp fun g hg => ⟨hg.1, fun k hk s hs => hg.2 s ⟨k, hk, hs⟩⟩⟩
  · refine fun h => ⟨fun s ⟨k, hk, hs⟩ => h.1 k hk s hs, fun x => ?_⟩
    by_cases hx : x ∈ l.slots
    · exact (h.2 x hx).imp fun g hg => ⟨hg.1, fun s ⟨k, hk, hs⟩ => hg.2 k hk s hs⟩
    · refine ⟨1, one_mem _, fun s ⟨k, hk, hs⟩ h' => hx ?_⟩
      have : s = x := (h.1 k hk s hs x h'
        (opposite_eq_self_of_notMem_aux fun y hy hxy => hx (hl.end_mem_slots hy hxy))).symm
      exact this ▸ hl.end_mem_slots hs (mem_singleton_self s)

/-- The slots of the outgoing open boundaries after renaming. -/
theorem outSlots_map (l : CellList α β) (J : Set (Fin β.numOpen)) (f : Perm ℕ) :
    outSlots (l.map (mapSlots f) : CellList α β) J = f '' outSlots l J := by
  ext s
  constructor
  · rintro ⟨o, ho, h⟩
    obtain ⟨y, hy, e⟩ := mem_map.1 h
    cases y <;> simp [mapSlots] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, ⟨_, ho, hy⟩, rfl⟩
  · rintro ⟨s, ⟨o, ho, h⟩, rfl⟩
    exact ⟨o, ho, mem_map.2 ⟨_, h, rfl⟩⟩

/-- Renaming the slots of a surface with rims. -/
theorem HasRims.map_slots (hl : l.IsNodal) (h : HasRims l J) (f : Perm ℕ) :
    HasRims (l.map (mapSlots f) : CellList α β) J := by
  rw [HasRims, outSlots_map]
  exact IsRims.image h f.injective (next_map l f) (fun _ _ x _ => opposite_map l f x)
    (opposite_opposite_aux hl)

/-- **Contracting an edge** between two discs does not change the rims. -/
theorem hasRims_contract_iff (hl : l.IsNodal) (h : IsContraction l l' p q) :
    HasRims l' J ↔ HasRims l J := by
  obtain ⟨h₁, h₂⟩ := opposite_edge_aux hl h.edge_mem
  rw [HasRims, h.next_eq, h.opposite_eq, show outSlots l' J = outSlots l J by
    simp only [outSlots, h.openOut_mem_iff]]
  exact isRims_contract_iff (ne_of_edge_mem hl h.edge_mem) h₁ h₂ h.sameCycle
    fun s => opposite_outSlots hl

/-- Surfaces with the same permutations and outgoing open boundaries have the same rims. -/
theorem hasRims_congr (hn : l'.next = l.next) (ho : l'.opposite = l.opposite)
    (hm : ∀ o s, openOut o s ∈ l' ↔ openOut o s ∈ l) : HasRims l' J ↔ HasRims l J := by
  simp only [HasRims, outSlots, hn, ho, hm]

/-- **The rims depend only on the ribbon graph.** -/
theorem isInvariant_hasRims : IsInvariant fun l : CellList α β => HasRims l J where
  congr hn ho hm _ := (hasRims_congr hn ho hm).2
  map_slots hl f h := h.map_slots hl f
  contract_iff hl h _ := hasRims_contract_iff hl h

/-- The rims do not depend on the order of the items. -/
theorem hasRims_perm_iff (hl : l.IsNodal) (h : l.Perm l') : HasRims l' J ↔ HasRims l J :=
  isInvariant_hasRims.perm_iff hl h

/-- The rims do not depend on the names of the slots. -/
theorem hasRims_map_slots_iff (hl : l.IsNodal) (f : Perm ℕ) :
    HasRims (l.map (mapSlots f) : CellList α β) J ↔ HasRims l J :=
  isInvariant_hasRims.map_slots_iff hl f

/-- **Joining two discs across an edge** does not change the rims. -/
theorem hasRims_merge_iff {R : CellList α β} {x y z : CellItem L (Fin β.numClosed) (Fin α.numClosed)
    (Fin α.numOpen) (Fin β.numOpen)} {U V : List ℕ}
    (hl : CellList.IsNodal (x :: y :: edge p q :: R)) (hx : x.word.map Prod.fst ~r U ++ [p])
    (hy : y.word.map Prod.fst ~r V ++ [q]) (hz : z.word.map Prod.fst ~r V ++ U)
    (hx' : x.ends = []) (hy' : y.ends = []) (hz' : z.ends = []) :
    HasRims (z :: R) J ↔ HasRims (x :: y :: edge p q :: R) J :=
  hasRims_contract_iff hl (isContraction_merge hl hx hy hz hx' hy' hz')

/-- **Related cells have the same rims.** -/
theorem hasRims_relation_iff {d c : ℤ} (hl : l.IsNodal) (h : CellRelation d l c l') (hc : c ≠ 0) :
    HasRims l' J ↔ HasRims l J :=
  isInvariant_hasRims.relation_iff hl h hc

end FurtherNotions.CircleCap
