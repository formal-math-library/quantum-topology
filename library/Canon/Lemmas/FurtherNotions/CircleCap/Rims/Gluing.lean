/-
Rims of composites and unions of cells.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.IsSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Relations

/-!
# Rims of composites and unions

* `FurtherNotions.CircleCap.HasRims.openGlue`: earlier surfaces keep the rims.
* `FurtherNotions.CircleCap.hasRims_disjointUnion_iff`: the rims of a union.
* `FurtherNotions.CircleCap.hasRims_reindex_iff`: renumbering the boundaries.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList Equiv Perm List

variable {L : Type u} {α β γ α' β' : OpenClosedBoundary L}

/-- The slots of the outgoing boundaries of a composite. -/
theorem outSlots_openGlue (l : CellList α β) (r : CellList β γ) (J : Set (Fin γ.numOpen)) :
    outSlots (CellList.openGlue l r) J = (2 * · + 1) '' outSlots r J := by
  ext s
  constructor
  · rintro ⟨o, ho, h⟩
    rcases mem_openGlue.1 h with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · cases x <;> simp [glueRightItem] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, ⟨_, ho, hx⟩, rfl⟩
    · cases x with
      | openOut o' b => cases h : inSlot r o' <;> simp [glueLeftItem, h] at e
      | _ => simp [glueLeftItem] at e
  · rintro ⟨s, ⟨o, ho, h⟩, rfl⟩
    exact ⟨o, ho, mem_openGlue.2 (.inl ⟨_, h, rfl⟩)⟩

/-- **Surfaces glued to the incoming boundaries** do not affect the rims. -/
theorem HasRims.openGlue (hβ : β.numClosed = 0) {l : CellList α β} {r : CellList β γ}
    (hl : l.IsNodal) (hr : r.IsNodal) {J : Set (Fin γ.numOpen)} (h : HasRims r J) :
    HasRims (CellList.openGlue l r) J := by
  have hs := hl.openGlue hβ hr
  rw [HasRims, outSlots_openGlue]
  refine IsRims.image h (fun x y h => by simpa using h) (next_openGlue_odd hβ)
    (fun s hs' x hx => ?_) (opposite_opposite hr)
  rcases opposite_cases hr x with h' | h' | h'
  · obtain rfl := h.eq_of_opposite s hs' x hx h'
    obtain ⟨o, -, ho⟩ := hs'
    rw [h']
    exact hs.opposite_eq_self (mem_openGlue.2 (.inl ⟨_, ho, rfl⟩)) rfl
  · exact (hs.opposite_edge (mem_openGlue.2 (.inl ⟨_, h', rfl⟩))).1
  · exact (hs.opposite_edge (mem_openGlue.2 (.inl ⟨_, h', rfl⟩))).2

/-- The slots of the outgoing boundaries of a union. -/
theorem outSlots_disjointUnion (l : CellList α β) (r : CellList α' β') (J : Set (Fin β.numOpen))
    (J' : Set (Fin β'.numOpen)) :
    outSlots (l.disjointUnion r) (Fin.castAdd _ '' J ∪ Fin.natAdd _ '' J') =
      (2 * ·) '' outSlots l J ∪ (2 * · + 1) '' outSlots r J' := by
  have ne (i : Fin β.numOpen) (j : Fin β'.numOpen) :
      Fin.castAdd β'.numOpen i ≠ Fin.natAdd β.numOpen j := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  ext s
  simp only [outSlots, disjointUnion_eq, mem_append, mem_map, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_image]
  constructor
  · rintro ⟨o, ho, ⟨x, hx, e⟩ | ⟨x, hx, e⟩⟩ <;> cases x <;>
      simp [leftItem, rightItem, transport] at e <;> obtain ⟨rfl, rfl⟩ := e <;> rename_i i _
    · refine .inl ⟨_, ⟨_, ?_, hx⟩, rfl⟩
      rcases ho with ⟨o, ho, e⟩ | ⟨o, -, e⟩
      · exact Fin.castAdd_injective _ _ e ▸ ho
      · exact absurd e (ne i o).symm
    · refine .inr ⟨_, ⟨_, ?_, hx⟩, rfl⟩
      rcases ho with ⟨o, -, e⟩ | ⟨o, ho, e⟩
      · exact absurd e (ne o i)
      · exact Fin.natAdd_injective _ _ e ▸ ho
  · rintro (⟨s, ⟨o, ho, h⟩, rfl⟩ | ⟨s, ⟨o, ho, h⟩, rfl⟩)
    · exact ⟨_, .inl ⟨o, ho, rfl⟩, .inl ⟨_, h, rfl⟩⟩
    · exact ⟨_, .inr ⟨o, ho, rfl⟩, .inr ⟨_, h, rfl⟩⟩

/-- **The rims of a union.** -/
theorem hasRims_disjointUnion_iff {l : CellList α β} {r : CellList α' β'} {J : Set (Fin β.numOpen)}
    {J' : Set (Fin β'.numOpen)} :
    HasRims (l.disjointUnion r) (Fin.castAdd _ '' J ∪ Fin.natAdd _ '' J') ↔
      HasRims l J ∧ HasRims r J' := by
  rw [HasRims, outSlots_disjointUnion]
  refine isRims_union_iff two_mul_injective two_mul_add_one_injective (fun x y => by omega)
    (fun x => ?_) (intertwines_next_left l r) (intertwines_opposite_left l r)
    (intertwines_next_right l r) (intertwines_opposite_right l r)
  obtain ⟨k, rfl | rfl⟩ := x.even_or_odd'
  · exact .inl ⟨k, rfl⟩
  · exact .inr ⟨k, rfl⟩

/-- Renumbering the boundaries. -/
theorem hasRims_reindex_iff (e : BoundaryIso α α') (f : BoundaryIso β β') {l : CellList α β}
    {J : Set (Fin β.numOpen)} : HasRims (l.reindex e f) (f.intervals '' J) ↔ HasRims l J := by
  have h : outSlots (l.reindex e f) (f.intervals '' J) = outSlots l J := by
    ext s
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, h⟩
      obtain ⟨x, hx, e⟩ := mem_map.1 h
      cases x <;> simp [transport] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, ho, hx⟩
    · rintro ⟨o, ho, h⟩
      exact ⟨_, ⟨o, ho, rfl⟩, mem_map.2 ⟨_, h, rfl⟩⟩
  rw [HasRims, HasRims, h, next_reindex, opposite_reindex]

end FurtherNotions.CircleCap
