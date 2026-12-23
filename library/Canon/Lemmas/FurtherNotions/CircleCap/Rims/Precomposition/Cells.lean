/-
Discs and strips that fill no gap between intervals.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Precomposition

/-!
# Discs and strips that fill no gap

Strips, and discs that merge intervals into one, fill no gap between intervals.

## Main results

* `FurtherNotions.CircleCap.fillsNoGap_relabelling`: strips.
* `FurtherNotions.CircleCap.fillsNoGap_mult`: discs that merge intervals.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList List

variable {L : Type u} {α β α' β' : OpenClosedBoundary L} {l : CellList α β} {r : CellList α' β'}

theorem HasStrip.disjointUnion {i : Fin α.numOpen} {o : Fin β.numOpen} (h : HasStrip l i o)
    (r : CellList α' β') :
    HasStrip (l.disjointUnion r) (Fin.castAdd _ i) (Fin.castAdd _ o) := by
  obtain ⟨s, h₁, h₂, h₃⟩ := h
  have hn (a : ℕ) : (l.disjointUnion r).next (2 * a) = 2 * l.next a := intertwines_next_left l r a
  have mem {x} (hx : x ∈ l) : leftItem α β α' β' x ∈ l.disjointUnion r := by
    rw [disjointUnion_eq]
    exact mem_append_left _ (mem_map_of_mem hx)
  refine ⟨2 * s, mem h₁, ?_, by rw [hn, hn, h₃]⟩
  rw [hn]
  exact mem h₂

theorem FillsNoGap.disjointUnion (hl : FillsNoGap l) (hr : FillsNoGap r) :
    FillsNoGap (l.disjointUnion r) := by
  intro o t ht
  have hn (a : ℕ) : (l.disjointUnion r).next (2 * a) = 2 * l.next a := intertwines_next_left l r a
  have hn' (a : ℕ) : (l.disjointUnion r).next (2 * a + 1) = 2 * r.next a + 1 :=
    intertwines_next_right l r a
  rw [disjointUnion_eq, mem_append, mem_map, mem_map] at ht
  obtain ⟨x, hx, e⟩ | ⟨x, hx, e⟩ := ht <;> cases x <;>
    simp [leftItem, rightItem, transport] at e <;> obtain ⟨-, rfl⟩ := e
  · obtain ⟨i, hi⟩ := hl _ _ hx
    refine ⟨Fin.castAdd _ i, ?_⟩
    rw [hn, disjointUnion_eq]
    exact mem_append_left _ (mem_map_of_mem hi)
  · obtain ⟨i, hi⟩ := hr _ _ hx
    refine ⟨Fin.natAdd _ i, ?_⟩
    rw [hn', disjointUnion_eq]
    exact mem_append_right _ (mem_map_of_mem hi)

theorem FillsNoGap.reindex (e : BoundaryIso α α') (f : BoundaryIso β β') (h : FillsNoGap l) :
    FillsNoGap (l.reindex e f) := by
  intro o t ht
  obtain ⟨x, hx, e'⟩ := mem_map.1 ht
  cases x <;> simp [transport] at e'
  obtain ⟨-, rfl⟩ := e'
  obtain ⟨i, hi⟩ := h _ _ hx
  refine ⟨e.intervals i, ?_⟩
  rw [next_reindex]
  exact mem_map_of_mem hi

theorem FillsNoGap.of_strips (hl : l.IsNodal) (h : ∀ o, ∃ i, HasStrip l i o) : FillsNoGap l := by
  intro o t ht
  obtain ⟨i, s, h₁, h₂, h₃⟩ := h o
  obtain rfl := hl.hasEnd_unique (e := .inr o) ht h₂
  exact ⟨i, by rwa [h₃]⟩

theorem hasStrip_relabelling (e : BoundaryIso α β) (o : Fin α.numOpen) :
    HasStrip (relabelling α β e.closed e.intervals) o (e.intervals o) := by
  have hn := (isNodal_relabelling _ _ e.closed e.intervals e.src_eq e.tgt_eq).nodup_slots
  obtain ⟨h₁, h₂, h₃⟩ : disc [(2 * (2 * o.val), some (α.tgt o)), (2 * (2 * o.val + 1),
      some (α.src o))] ∈ relabelling α β e.closed e.intervals ∧ openOut (e.intervals o)
        (2 * (2 * o.val + 1)) ∈ relabelling α β e.closed e.intervals ∧
          openIn o (2 * (2 * o.val)) ∈ relabelling α β e.closed e.intervals := by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact mem_append_left _ (mem_flatMap.2 ⟨o, mem_finRange o, by simp⟩)
  have h₄ := next_apply_of_mem_word hn h₁ (a := 2 * (2 * o.val)) (by simp [word])
  have h₅ := next_apply_of_mem_word hn h₁ (a := 2 * (2 * o.val + 1)) (by simp [word])
  simp [word] at h₄ h₅
  exact ⟨_, h₃, by rwa [h₄], by rw [h₄, h₅]⟩

theorem fillsNoGap_relabelling (e : BoundaryIso α β) :
    FillsNoGap (relabelling α β e.closed e.intervals) :=
  .of_strips (isNodal_relabelling _ _ _ _ e.src_eq e.tgt_eq) fun o =>
    ⟨e.intervals.symm o, by simpa using hasStrip_relabelling e (e.intervals.symm o)⟩

theorem fillsNoGap_mult (M : List L) (hM : 3 ≤ M.length) : FillsNoGap (Disc.mult M hM).cell := by
  intro o t ht
  have hs : (Disc.mult M hM).source.length = M.length - 1 := by simp [Disc.source, arcs]
  have hb : (Disc.mult M hM).branes.length = M.length := length_rotate M 1
  have hw : ((Disc.mult M hM).branes.zipIdx.map fun p => (p.2, some p.1)).map Prod.fst =
      List.range M.length := by
    rw [← hb]
    exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  obtain rfl : t = M.length - 1 := by
    have ho : o.val = 0 := Nat.lt_one_iff.1 o.isLt
    simp [Disc.cell] at ht
    omega
  refine ⟨⟨0, by show 0 < (Disc.mult M hM).source.length; omega⟩, ?_⟩
  have h := next_apply_of_mem_word (Disc.isNodal_cell _).nodup_slots
    (x := disc ((Disc.mult M hM).branes.zipIdx.map fun p => (p.2, some p.1)))
    (mem_cons_self ..) (a := M.length - 1) (by rw [word, hw, mem_range]; omega)
  have h' := List.formPerm_apply_getElem (List.range M.length) List.nodup_range (M.length - 1)
    (by simp; omega)
  rw [word, hw] at h
  simp at h'
  rw [h, h', Nat.sub_add_cancel (by omega), Nat.mod_self]
  exact mem_append_right _ (mem_map_of_mem (mem_finRange _))

end FurtherNotions.CircleCap
