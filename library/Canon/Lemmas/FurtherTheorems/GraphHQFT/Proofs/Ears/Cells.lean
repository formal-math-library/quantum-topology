/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Half
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Sheets
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Cell

/-!
# The triangles of a graph without one coupon

Near the hole of a slot there are only the triangles of this slot, less their outer sides.  The
sheets of a graph without one coupon are those of the graph, except near one hole.

## Main results

* `FurtherTheorems.GraphHQFT.near_slot`: the triangles near a slot.
* `FurtherTheorems.GraphHQFT.CutGraph.IsErasable.sheet_erase`: the sheets stay.
-/

open Set
open FieldTheoryResults.PinchCollar (Segment radialPush radialPush_of_le)
open FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **Near a slot** there are only the triangles of this slot, less their outer sides. -/
theorem near_slot {r : ℕ} (hr : 0 < r) {j j' : Fin r} {m : Fin 4} {q : stdSimplex ℝ (Fin 3)}
    (h : ‖(stdFace hr (cellTriangle j' m) q : ℂ) - (j : ℕ)‖ < 1 / 10) :
    j' = j ∧ ringHeight m q < 1 := by
  set t := wholeSegment hr
  set x : page r := (turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
    (cellTriangle j' m : Fin (4 * (r + 1))) q
  set y : page r := stdMoved hr (cellTriangle j' m) q
  have hxy : t.coord y = radialPush t.core t.rect t.gauge 1 (t.coord x) := t.coord_movedPoint _
  have hcore : t.rect (t.coord x) ≤ t.core := by
    rw [← t.rect_radialPush_le_iff ⟨zero_le_one, le_rfl⟩, ← hxy, t.coord_of_near (k := j) h.le]
    exact t.rect_le_core (Nat.zero_le _) (by simp [t, wholeSegment]) h.le
  rw [radialPush_of_le t.core_mem.1 hcore] at hxy
  have hnear : ‖(x : ℂ) - (j : ℕ)‖ < 1 / 10 := t.coord_injective hxy ▸ h
  set s : Segment r := ⟨j, 1, one_pos, j.isLt⟩
  have hs : s.gauge (s.coord x) < 1 := by
    rw [s.coord_of_near hnear.le]
    exact s.gauge_lt_one_of_slot le_rfl (Nat.lt_succ_self _) hnear.le
  have hi : (cellTriangle j' m : Fin (4 * (r + 1))) ∈ segmentTriangles r s.first s.size :=
    by_contra fun hi => (notMem_segmentOpen_iff []).2 ⟨_, hi, q, rfl⟩
      ((s.mem_segmentOpen_iff [] x).2 hs)
  obtain ⟨⟨i, c⟩, hc⟩ := s.exists_index_eq hi
  have hj : s.slot i = j := Fin.ext (by simp [Segment.slot, s])
  obtain ⟨rfl, hm⟩ : j' = j ∧ s.index (i, cellKind m) = cellIndex j' m := by
    have hc := (number r).injective hc
    fin_cases m <;> rcases c with (_ | _) | (_ | _) <;>
      simp_all [Segment.index, Segment.gapOf, cellIndex, cellKind]
  refine ⟨rfl, (ringHeight_mem m q).2.lt_of_ne fun h₁ => hs.ne ?_⟩
  have := (gauge_eq_one_iff [] s i rfl m q).2 h₁
  rwa [hm] at this

namespace CutGraph.IsErasable

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e)

/-- The old arc at a slot. -/
theorem old_sideArc (c : Fin h.erase.coupons) (b : Bool) (j : Fin (h.erase.size c)) :
    h.old (h.erase.sideArc c b j) b = Γ.sideArc (Γ.keep D c) b j := by
  cases b
  · rfl
  · exact congrArg (fun a => Γ.perm.symm (h.keepArc a)) (h.restPerm.apply_symm_apply _)

/-- The half of the arc at a slot stays, unless it goes through the coupon `D`. -/
theorem half_sideArc {c : Fin h.erase.coupons} {b : Bool} {j : Fin (h.erase.size c)}
    (hb : b = e ∨ h.old (h.erase.sideArc c b j) false ≠ Γ.above D) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ halfBox b) :
    h.erase.half (h.erase.sideArc c b j) b p = Γ.half (Γ.sideArc (Γ.keep D c) b j) b p := by
  have ho := h.old_sideArc c b j
  by_cases hn : h.old (h.erase.sideArc c b j) false = Γ.above D
  · obtain rfl := hb.resolve_right (not_not.2 hn)
    obtain ⟨hp, ht⟩ := hp
    cases b
    · rw [← ho, hn]
      exact h.half_erase_false hn ⟨hp.1, trivial, hp.2.2⟩ ht
    · rw [← ho, h.old_true_of_eq hn]
      exact h.half_erase_true hn ⟨hp.1, trivial, hp.2.2⟩ ht
  · rw [h.half_erase_of_ne hn, ← ho]
    cases b
    exacts [rfl, by rw [h.old_true_of_ne hn]]

/-- **The sheets stay** when the coupon `D` is erased, away from the hole whose arc goes through
`D`. -/
theorem sheet_erase (c : Fin h.erase.coupons) (b : Bool) (z : couponPage (h.erase.size c))
    (hz : ∀ j, b = !e → h.old (h.erase.sideArc c b j) false = Γ.above D →
      1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖) :
    h.erase.sheet c b z = Γ.sheet (Γ.keep D c) b z := by
  change sheetMap (h.erase.size_pos c) (h.erase.coupon c)
      (fun j => h.erase.half (h.erase.sideArc c b j) b) b z =
    sheetMap (Γ.size_pos (Γ.keep D c)) (Γ.coupon (Γ.keep D c))
      (fun j => Γ.half (Γ.sideArc (Γ.keep D c) b j) b) b z
  by_cases H : ∀ j : Fin (h.erase.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖
  · rw [sheetMap_of_forall_le _ _ _ _ H, sheetMap_of_forall_le _ _ _ _ H]
  push Not at H
  obtain ⟨j, hj⟩ := H
  rw [sheetMap_of_lt _ _ _ _ hj, sheetMap_of_lt _ _ _ _ hj]
  refine h.half_sideArc ?_ (tubeBox_mem_halfBox b (z.2.2.2 j) hj.le)
  by_contra! hn
  exact hj.not_ge (hz j (by cases b <;> cases e <;> simp_all) hn.2)

end CutGraph.IsErasable

end FurtherTheorems.GraphHQFT

end
