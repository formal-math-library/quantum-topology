/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.SheetIsotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Curves

/-!
# The viewer's halves of the sheets of a cut graph

The half of a sheet on the viewer's side is simply connected.  It has the points in front of the
coupon on its side of the middle, and those of the half of an arc above the strips.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.front`: the halves.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.isSimplyConnected_front`
* `FurtherTheorems.GraphHQFT.CutGraph.coupon_mem_front`, `half_mem_front`: points of the boxes.
-/

open Set Complex Filter Topology FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open HQFTExterior (arcOuter couponOuter)
open FurtherProofs.HQFTComparison

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A push over the rectangle takes no point of the far half to the viewer's half. -/
theorem im_neg_of_localPush {r : ℕ} {v : ℂ × ℝ} (h : (localPush r v).1.im < 0) : v.1.im < 0 := by
  by_contra! hv
  let f : ℝ → ℝ := fun t => (localPush r (v.1 + t * I, v.2)).1.im
  have hf : Continuous f := continuous_im.comp (continuous_fst.comp
    ((continuous_localPush r).comp (by fun_prop)))
  have h₀ : f 0 = (localPush r v).1.im := by simp [f]
  refine h.not_ge (h₀ ▸ ge_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_))
  have hi : (v.1 + t * I).im = v.1.im + t := by simp
  have := mul_im_localPush_pos r (v := (v.1 + t * I, v.2)) (by rw [hi]; positivity)
  exact (pos_of_mul_pos_right this (by rw [hi]; positivity)).le

/-- It keeps the two sides of the coupon. -/
theorem mul_snd_localPush_pos (r : ℕ) {v : ℂ × ℝ} (h : v.2 ≠ 0) (h' : |v.2| ≤ 1 / 8) :
    0 < v.2 * (localPush r v).2 := by
  set u := squareRow r (spreadMove r v)
  have hu : u.2 = v.2 := rfl
  obtain ⟨k₁, k₂⟩ := timeHeight_mem r u.1
  have hr : round v.2 = 0 := round_eq_zero_iff.2
    ⟨by linarith [(abs_le.1 h').1], by linarith [(abs_le.1 h').2]⟩
  have e : (localPush r v).2 = oddBend 0 (1 / 8) (timeHeight r u.1) (1 / 4) v.2 := by
    show (lowerMove r u).2 = _
    rw [lowerMove_apply]
    simp [timeBend, hu, hr]
  rw [e]
  exact mul_oddBend_pos (by norm_num) (by norm_num) (by linarith) (by linarith) le_rfl h

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) (c : Fin Γ.coupons) (b : Bool)

/-- **The viewer's half of a sheet.** -/
def front : Set W.W :=
  Γ.sheet c b '' {z | (z : ℂ).im < 0}

/-- It is on the edge of the thickened graph. -/
theorem front_subset : Γ.front c b ⊆ Γ.body ∩ Γ.exterior := by
  rw [← Γ.iUnion_range_sheet]
  rintro _ ⟨z, -, rfl⟩
  exact mem_iUnion₂.2 ⟨c, b, mem_range_self _⟩

/-- A sheet does not meet itself. -/
theorem injective_sheet : Function.Injective (Γ.sheet c b) := fun z z' e => by
  obtain ⟨-, h, -⟩ | ⟨j, j', -, -, h, -⟩ := Γ.sheet_eq_sheet e
  · exact Subtype.ext h
  · cases b <;> simp at h

/-- **The viewer's half of a sheet is simply connected.** -/
theorem isSimplyConnected_front : IsSimplyConnected (Γ.front c b) := by
  have : CompactSpace (couponPage (Γ.size c)) :=
    isCompact_iff_compactSpace.1 (isCompact_couponPage _)
  refine ((Γ.sheet c b).continuous.isClosedEmbedding
    (Γ.injective_sheet c b)).isEmbedding.isSimplyConnected_image.2 ?_
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, show Subtype.val ''
    {z : couponPage (Γ.size c) | (z : ℂ).im < 0} = nearHalf (Γ.size c) from
      Subtype.image_preimage_coe _ {z : ℂ | z.im < 0}]
  have := contractibleSpace_nearHalf (Γ.size_pos c)
  exact SimplyConnectedSpace.ofContractible _

/-- **The front of the coupon** on the side of the sheet. -/
theorem coupon_mem_front {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : cond b (1 / 2 ≤ t) (t ≤ 1 / 2)) : Γ.coupon c (s, t, 1) ∈ Γ.front c b := by
  obtain ⟨x, hx⟩ := (pushBox (Γ.size_pos c)).surjective (s, t, 1)
  obtain ⟨hpage, hramp⟩ := (pushBox_mem_couponOuter_iff (Γ.size_pos c) x).1
    (hx ▸ ⟨⟨hs, ht, by norm_num⟩, by simp⟩)
  obtain ⟨z, hz, hfar, hzx⟩ := exists_narrowed_eq hpage
  have hx' := hx
  rw [pushBox_apply] at hx'
  simp only [couponBox, Prod.mk.injEq] at hx'
  obtain ⟨-, h₂, h₃⟩ := hx'
  have hR := (couponRamp_mem (Γ.size c) x.1).2
  have hT : x.2 = sheetSign b * (couponRamp (Γ.size c) x.1 / 8) := by
    have key : x.2 ≠ 0 → 0 < x.2 * (localPush (Γ.size c) x).2 := fun h =>
      mul_snd_localPush_pos _ h (by linarith)
    cases b
    · have : 0 ≤ x.2 := by
        by_contra! h
        have := neg_of_mul_pos_right (key h.ne) h.le
        simp only [cond_false] at hb
        linarith
      rw [← hramp, abs_of_nonneg this]
      simp [sheetSign]
    · have : x.2 ≤ 0 := by
        by_contra! h
        have := pos_of_mul_pos_right (key h.ne') h.le
        simp only [cond_true] at hb
        linarith
      rw [← hramp, abs_of_nonpos this]
      simp only [sheetSign, cond_true]
      ring
  refine ⟨⟨z, hz⟩, ?_, ?_⟩
  · obtain ⟨a, ha, e⟩ := exists_im_narrowed hfar
    have : x.1.im < 0 := im_neg_of_localPush (by linarith)
    rw [hzx] at e
    exact neg_of_mul_neg_right (e ▸ this) ha.le
  · rw [Γ.sheet_of_forall_le c b hfar, hzx, ← hT, hx]

/-- **The half of an arc** above the strips. -/
theorem half_mem_front (j : Fin (Γ.size c)) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox b)
    (hout : p ∈ arcOuter) (hz : 0 < p.2.2) : Γ.half (Γ.sideArc c b j) b p ∈ Γ.front c b := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  obtain ⟨o, h₀, h₁, rfl⟩ := exists_tubeBox_eq hp hout
  have hj : ((j : ℕ) : ℂ) + o - (j : ℕ) = o := add_sub_cancel_left _ _
  refine ⟨⟨(j : ℕ) + o, mem_couponPage_of_near j (by rwa [hj])
    (by rw [hj]; exact h₁.trans (by rw [hw]; norm_num))⟩, ?_, ?_⟩
  · show (((j : ℕ) : ℂ) + o).im < 0
    simp only [tubeBox] at hz
    rw [add_im, natCast_im, zero_add]
    by_contra! h
    rcases h.eq_or_lt with h | h
    · simp [squared, ← h] at hz
    · linarith [pos_of_mul_pos_right (mul_im_squared_pos h.ne') h.le]
  · exact (Γ.sheet_of_le c b (j := j) (by rw [hj]; exact h₁)).trans (by rw [hj])

end CutGraph

end FurtherTheorems.GraphHQFT

end
