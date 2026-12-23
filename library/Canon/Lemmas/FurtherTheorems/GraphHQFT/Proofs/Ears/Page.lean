/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Cell

/-!
# The annulus of a slot on the rectangle of a coupon

The four triangles of a slot on the rectangle of a coupon meet as those of the standard annulus.
The inner circle goes to the edge of the hole, in the same way for all slots of all coupons.

## Main results

* `FurtherTheorems.GraphHQFT.stdFace_eq_stdFace_iff`: where the triangles of a slot meet.
* `FurtherTheorems.GraphHQFT.stdFace_sub_eq`, `norm_stdFace_sub_eq_iff`: the edge of the hole.
* `FurtherTheorems.GraphHQFT.ringHeight_eq_one`, `ringHeight_eq_one_of_ne`: only the outer circle meets
  the edge of the rectangle and the other slots.
* `FurtherTheorems.GraphHQFT.couponRamp_stdFace_eq_zero_iff`: the edge of a rectangle with one slot.
-/

open Set Function
open FieldTheoryResults.PinchCollar FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {r r' : ℕ} {hr : 0 < r} {hr' : 0 < r'} {j : Fin r} {j' : Fin r'} {m m' : Fin 4}
  {q q' : stdSimplex ℝ (Fin 3)}

theorem stdTri_cellTriangle (hr : 0 < r) (j : Fin r) (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    stdTri (cellTriangle j m) q = (turnedLayering ([] : List (Fin (r - 1) × Bool))).tri 0
      (number r ((wholeSegment hr).index (j, cellKind m))) q := by
  rw [← cellStd_cellKind hr]
  rfl

/-- **The triangles of a slot** meet as those of the standard annulus. -/
theorem stdFace_eq_stdFace_iff : stdFace hr (cellTriangle j m) q =
    stdFace hr (cellTriangle j m') q' ↔ ring m q = ring m' q' := by
  rw [← tri_eq_tri_iff [] (wholeSegment hr) j, ← stdTri_cellTriangle, ← stdTri_cellTriangle]
  refine ⟨fun h => stdMoved_injective hr (congrArg (fun z : couponPage r => (z : ℂ)) h),
    fun h => Subtype.ext ?_⟩
  show ((wholeSegment hr).movedPoint ⟨_, _⟩ : ℂ) = (wholeSegment hr).movedPoint ⟨_, _⟩
  congr 3
  exact Subtype.ext h

/-- The inner circle consists of the two sides of the slit. -/
theorem exists_slit_eq (h : ringHeight m q = 0) : ∃ b u,
    ring m q = ring (cond b 1 2) (stdSimplex.map (slitCorner b).succAbove u) := by
  obtain ⟨h₀, h₃⟩ :=
    (add_eq_zero_iff_of_nonneg (ringWeight_nonneg m q 0) (ringWeight_nonneg m q 3)).1 h
  have hs := stdSimplex.sum_eq_one q
  rw [Fin.sum_univ_three] at hs
  fin_cases m
  · have h₀ : q 0 = 0 := h₀
    have h₃ : q 2 = 0 := h₃
    have h₁ : q 1 = 1 := by linarith
    refine ⟨true, stdSimplex.vertex 0, ring_eq_ring_iff_weight.2 ⟨?_, fun h => by simp at h⟩⟩
    rw [stdSimplex.map_vertex, show (slitCorner true).succAbove 0 = 0 from rfl]
    simp [ringWeight, h₀, h₁, h₃]
  · obtain ⟨u, hu⟩ := stdSimplex.exists_map_succAbove_eq 2 q h₃
    exact ⟨true, u, congrArg _ hu.symm⟩
  · obtain ⟨u, hu⟩ := stdSimplex.exists_map_succAbove_eq 0 q h₀
    exact ⟨false, u, congrArg _ hu.symm⟩
  · have h₀ : q 0 = 0 := h₀
    have h₃ : q 2 = 0 := h₃
    have h₁ : q 1 = 1 := by linarith
    refine ⟨true, stdSimplex.vertex 1, ring_eq_ring_iff_weight.2 ⟨?_, fun h => by simp at h⟩⟩
    rw [stdSimplex.map_vertex, show (slitCorner true).succAbove 1 = 1 from rfl]
    simp [ringWeight, h₀, h₁, h₃]

/-- **The edge of the hole** is the inner circle, in the same way for all slots. -/
theorem stdFace_sub_eq (h : ringHeight m q = 0) : (stdFace hr (cellTriangle j m) q : ℂ) - (j : ℕ) =
    stdFace hr' (cellTriangle j' m) q - (j' : ℕ) := by
  obtain ⟨b, u, e⟩ := exists_slit_eq h
  have key : ∀ {r : ℕ} (hr : 0 < r) (j : Fin r),
      (stdFace hr (cellTriangle j m) q : ℂ) - (j : ℕ) = slitOffset b u := fun hr j => by
    rw [stdFace_eq_stdFace_iff.2 e, coe_stdFace_slit hr j b _ (by cases b <;> rfl),
      add_sub_cancel_left]
  rw [key, key]

/-- Only the inner circle goes to the edge of the hole. -/
theorem norm_stdFace_sub_eq_iff :
    ‖(stdFace hr (cellTriangle j m) q : ℂ) - (j : ℕ)‖ = 1 / 20 ↔ ringHeight m q = 0 := by
  constructor
  · intro h
    obtain ⟨b, u, e⟩ := exists_slitOffset_eq h
    have hi : stdFace hr (cellTriangle j m) q = stdFace hr (cellTriangle j (cond b 1 2))
        (stdSimplex.map (slitCorner b).succAbove u) := Subtype.ext (by
      rw [coe_stdFace_slit hr j b _ (by cases b <;> rfl), e, add_sub_cancel])
    have hs := stdSimplex.map_succAbove_apply_self (slitCorner b) u
    refine (congrArg (fun z : Circle × unitInterval => (z.2 : ℝ))
      (stdFace_eq_stdFace_iff.1 hi)).trans ?_
    cases b
    exacts [(add_zero _).trans hs, (zero_add _).trans hs]
  · intro h
    obtain ⟨b, u, e⟩ := exists_slit_eq h
    rw [stdFace_eq_stdFace_iff.2 e, coe_stdFace_slit hr j b _ (by cases b <;> rfl),
      add_sub_cancel_left, norm_slitOffset]

theorem ringHeight_eq_one_iff :
    ringHeight m q = 1 ↔ ringWeight m q 1 = 0 ∧ ringWeight m q 2 = 0 := by
  have h := sum_ringWeight m q
  have h₁ := ringWeight_nonneg m q 1
  have h₂ := ringWeight_nonneg m q 2
  rw [ringHeight]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    linarith

/-- Only the outer circle is on the edge of the rectangle. -/
theorem ringHeight_eq_one (h : couponRamp r (stdFace hr (cellTriangle j m) q : ℂ) = 0) :
    ringHeight m q = 1 := by
  have h := (couponRamp_stdMoved_eq_zero_iff hr _ q).1 h
  rw [stdTri_cellTriangle hr] at h
  have e := weight_slotVertex (wholeSegment hr) j m q
  by_contra hh
  refine ((wholeSegment hr).gauge_lt_one_of_end [] j ?_).ne h
  by_contra! H
  exact hh (ringHeight_eq_one_iff.2 ⟨(e 1).symm.trans H.1, (e 2).symm.trans H.2⟩)

/-- Different slots meet in the outer circles only. -/
theorem ringHeight_eq_one_of_ne {i : Fin r} (hij : j ≠ i)
    (h : stdFace hr (cellTriangle j m) q = stdFace hr (cellTriangle i m') q') :
    ringHeight m q = 1 := by
  have h := stdMoved_injective hr (congrArg (fun z : couponPage r => (z : ℂ)) h)
  rw [stdTri_cellTriangle hr, stdTri_cellTriangle hr] at h
  have e := weight_slotVertex (wholeSegment hr) j m q
  have hi := weight_cell (wholeSegment hr) i m' q'
  rw [turnedWeight_eq_of_tri_eq [] h] at e
  have hs : (wholeSegment hr).slot i ≠ (wholeSegment hr).slot j := by
    simpa [Segment.slot, wholeSegment, Fin.ext_iff] using Ne.symm hij
  refine ringHeight_eq_one_iff.2 ⟨(e 1).symm.trans ((hi _).trans ?_),
    (e 2).symm.trans ((hi _).trans ?_)⟩ <;> simp [Fin.sum_univ_four, slotVertex, hs]

/-- The edge of a rectangle with one slot is the outer circle. -/
theorem couponRamp_stdFace_eq_zero_iff (h : r = 1) :
    couponRamp r (stdFace hr (cellTriangle j m) q : ℂ) = 0 ↔ ringHeight m q = 1 := by
  rw [← gauge_eq_one_iff [] (wholeSegment hr) j h, ← stdTri_cellTriangle]
  exact couponRamp_stdMoved_eq_zero_iff hr _ q

end FurtherTheorems.GraphHQFT

end
