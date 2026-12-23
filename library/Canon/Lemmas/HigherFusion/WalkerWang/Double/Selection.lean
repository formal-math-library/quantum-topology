import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.HigherFusion.WalkerWang.Double.Graph
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Mathlib.Data.Finset.Sort

/-!
# The points of selected plaquette curves

The points of some of the curves of a family, numbered afresh on each side of a hexagon in the
old order. The two sides of a point are selected together, so the new numbers still fit across
the middle of an edge and across a corner.

## Main definitions

* `HigherFusion.WalkerWang.Selected`: the points of selected curves.
* `HigherFusion.WalkerWang.sideSelection`, `HigherFusion.WalkerWang.selectedPoint`: those on one
  side, and the one with a given new number.

## Main results

* `HigherFusion.WalkerWang.orderEmbOfFin_rev`: numbering against a reversed copy of a set.
* `HigherFusion.WalkerWang.card_sideSelection_flip`,
  `HigherFusion.WalkerWang.card_sideSelection_corner`: both sides of an edge or corner have
  equally many selected points.
-/

open CombinatorialMapB LatticeConjectures

namespace HigherFusion.WalkerWang

universe u

/-- If a set is the reversed copy of another one, its elements in order are the reversed elements
of the other one in the opposite order. -/
theorem orderEmbOfFin_rev {n m k l : ℕ} {s : Finset (Fin n)} {t : Finset (Fin m)} (hnm : n = m)
    (h : ∀ i, Fin.cast hnm i.rev ∈ t ↔ i ∈ s) (hs : s.card = k) (ht : t.card = l)
    (hkl : k = l)
    (i : Fin k) :
    t.orderEmbOfFin ht (Fin.cast hkl i.rev) = Fin.cast hnm (s.orderEmbOfFin hs i).rev := by
  subst hnm hkl
  have hf : (fun j => (s.orderEmbOfFin hs j.rev).rev) = t.orderEmbOfFin ht := by
    refine Finset.orderEmbOfFin_unique ht (fun j => ?_) fun j j' hj => ?_
    · exact (h _).2 (Finset.orderEmbOfFin_mem _ _ _)
    · exact Fin.rev_lt_rev.2 ((s.orderEmbOfFin hs).strictMono (Fin.rev_lt_rev.2 hj))
  have := congrFun hf i.rev
  rw [Fin.rev_rev] at this
  simpa using this.symm

/-- Equal sets have the same elements in order. -/
theorem orderEmbOfFin_congr {n k l : ℕ} {s t : Finset (Fin n)} (hst : s = t) (hs : s.card = k)
    (ht : t.card = l) (hkl : k = l) (i : Fin k) :
    t.orderEmbOfFin ht (Fin.cast hkl i) = s.orderEmbOfFin hs i := by
  subst hst hkl
  rfl

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (Pr : P → Prop)

/-- The points of the selected curves. -/
def Selected (x : Γ.SidePoint L.mid L.corner) : Prop :=
  ∃ r, Pr r ∧ (x ∈ L.loop r ∨ L.chord x ∈ L.loop r)

variable {L Pr}

/-- A chord has both its ends selected or none. -/
theorem selected_chord (x : Γ.SidePoint L.mid L.corner) :
    Selected L Pr (L.chord x) ↔ Selected L Pr x := by
  simp only [Selected, L.chord_chord, or_comm]

/-- The start of a selected curve is selected. -/
theorem selected_start {r : P} (hr : Pr r) : Selected L Pr (L.start r) :=
  ⟨r, hr, Or.inl (L.mem_loop_iff_iterate.2 ⟨0, rfl⟩)⟩

/-- The other side of a selected point is selected. -/
theorem Selected.join {x : Γ.SidePoint L.mid L.corner} (h : Selected L Pr x) :
    Selected L Pr (joinPoint x) := by
  obtain ⟨r, hr, h | h⟩ := h
  · obtain ⟨n, hn⟩ := L.mem_loop_iff_iterate.1 h
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show n + Function.minimalPeriod L.next (L.start r) ≠ 0 by
        have := L.minimalPeriod_next_pos (L.start r); omega)
    refine ⟨r, hr, Or.inr (L.mem_loop_iff_iterate.2 ⟨k, ?_⟩)⟩
    have h1 : L.next (L.next^[k] (L.start r)) = x := by
      rw [← Function.iterate_succ_apply' L.next, show k.succ = n +
        Function.minimalPeriod L.next (L.start r) from hk.symm, Function.iterate_add_apply,
        Function.iterate_minimalPeriod, hn]
    rw [← h1]
    simp only [PlaquetteCurves.next, joinPoint_joinPoint, L.chord_chord]
  · refine ⟨r, hr, Or.inl ?_⟩
    have := L.iterate_next_mem_loop h 1
    simpa [PlaquetteCurves.next, L.chord_chord] using this

/-- Both sides of a point are selected or none. -/
theorem selected_joinPoint (x : Γ.SidePoint L.mid L.corner) :
    Selected L Pr (joinPoint x) ↔ Selected L Pr x :=
  ⟨fun h => by simpa only [joinPoint_joinPoint] using h.join, Selected.join⟩

/-- The hexagon of a selected point is at a vertex of a selected curve. -/
theorem Selected.exists_vert_mem [DecidableEq V] {x : Γ.SidePoint L.mid L.corner}
    (h : Selected L Pr x) : ∃ r, Pr r ∧ Γ.vert x.1 ∈ L.plaquetteVertices r := by
  obtain ⟨r, hr, h | h⟩ := h
  · exact ⟨r, hr, List.mem_toFinset.2 (List.mem_map.2 ⟨x, h, rfl⟩)⟩
  · exact ⟨r, hr, List.mem_toFinset.2 (List.mem_map.2 ⟨_, h, L.chord_vert x⟩)⟩

variable (L Pr) in
open Classical in
/-- The selected points on one side. -/
noncomputable def sideSelection (d : D) (c top : Bool) :
    Finset (Fin (Γ.sidePoints L.mid L.corner d c top)) :=
  Finset.univ.filter fun i => Selected L Pr ⟨d, c, top, i⟩

/-- Membership in the selection of a side. -/
theorem mem_sideSelection {d : D} {c top : Bool}
    {i : Fin (Γ.sidePoints L.mid L.corner d c top)} :
    i ∈ sideSelection L Pr d c top ↔ Selected L Pr ⟨d, c, top, i⟩ := by
  simp [sideSelection]

variable (L Pr) in
/-- The selected point number `j` of a side. -/
noncomputable def selectedPoint (d : D) (c top : Bool)
    (j : Fin (sideSelection L Pr d c top).card) : Γ.SidePoint L.mid L.corner :=
  ⟨d, c, top, (sideSelection L Pr d c top).orderEmbOfFin rfl j⟩

/-- A selected point is selected. -/
theorem selected_selectedPoint (d : D) (c top : Bool)
    (j : Fin (sideSelection L Pr d c top).card) : Selected L Pr (selectedPoint L Pr d c top j) :=
  mem_sideSelection.1 (Finset.orderEmbOfFin_mem _ _ _)

/-- Every selected point has a number. -/
theorem exists_selectedPoint_eq {x : Γ.SidePoint L.mid L.corner} (h : Selected L Pr x) :
    ∃ j, selectedPoint L Pr x.1 x.2.1 x.2.2.1 j = x := by
  obtain ⟨d, c, top, i⟩ := x
  obtain ⟨j, hj⟩ : i ∈ Set.range ((sideSelection L Pr d c top).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_sideSelection.2 h
  exact ⟨j, by simp only [selectedPoint, hj]⟩

/-- The selection of the two sheets at a corner is the same. -/
theorem sideSelection_corner (d : D) (top : Bool) :
    sideSelection L Pr d true top = sideSelection L Pr d true (!top) := by
  ext i
  rw [mem_sideSelection, mem_sideSelection]
  exact (selected_joinPoint _).symm

/-- Across the middle of an edge a point is selected with its image. -/
theorem mem_sideSelection_flip (d : D) (top : Bool)
    (i : Fin (Γ.sidePoints L.mid L.corner d false top)) :
    Fin.cast (congrArg (fun e => L.mid e top) ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)))
        i.rev ∈
        sideSelection L Pr (Γ.flip d) false top ↔ i ∈ sideSelection L Pr d false top := by
  rw [mem_sideSelection, mem_sideSelection]
  exact selected_joinPoint (⟨d, false, top, i⟩ : Γ.SidePoint L.mid L.corner)

/-- The two ends of an edge see equally many selected points in a sheet. -/
theorem card_sideSelection_flip (d : D) (top : Bool) :
    (sideSelection L Pr d false top).card = (sideSelection L Pr (Γ.flip d) false top).card := by
  have h : Γ.sidePoints L.mid L.corner d false top =
      Γ.sidePoints L.mid L.corner (Γ.flip d) false top :=
    congrArg (fun e => L.mid e top) ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl))
  refine Finset.card_bij (fun i _ => Fin.cast h i.rev)
    (fun i hi => (mem_sideSelection_flip d top i).2 hi)
    (fun i _ j _ hij => Fin.rev_injective (Fin.cast_injective h hij)) fun j hj => ?_
  refine ⟨(Fin.cast h.symm j).rev, (mem_sideSelection_flip d top _).1 ?_, by simp⟩
  simpa using hj

/-- Both sheets at a corner have equally many selected points. -/
theorem card_sideSelection_corner (d : D) (top : Bool) :
    (sideSelection L Pr d true top).card = (sideSelection L Pr d true true).card := by
  cases top
  · exact congrArg Finset.card (sideSelection_corner d false)
  · rfl

/-- The new numbering fits across the middle of an edge. -/
theorem joinPoint_selectedPoint_mid (d : D) (top : Bool)
    (j : Fin (sideSelection L Pr d false top).card) :
    joinPoint (selectedPoint L Pr d false top j) =
      selectedPoint L Pr (Γ.flip d) false top
        (Fin.cast (card_sideSelection_flip d top) j.rev) := by
  simp only [selectedPoint, joinPoint, orderEmbOfFin_rev
    (congrArg (fun e => L.mid e top) ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)))
    (mem_sideSelection_flip d top) rfl rfl (card_sideSelection_flip d top) j]

/-- The new numbering fits across a corner. -/
theorem joinPoint_selectedPoint_corner (d : D) (top : Bool)
    (j : Fin (sideSelection L Pr d true top).card) :
    joinPoint (selectedPoint L Pr d true top j) =
      selectedPoint L Pr d true (!top)
        (Fin.cast (congrArg Finset.card (sideSelection_corner d top)) j) := by
  simp only [selectedPoint, joinPoint, orderEmbOfFin_congr (sideSelection_corner d top) rfl rfl
    (congrArg Finset.card (sideSelection_corner d top)) j]

end HigherFusion.WalkerWang
