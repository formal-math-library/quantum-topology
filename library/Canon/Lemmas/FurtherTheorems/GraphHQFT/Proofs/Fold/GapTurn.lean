/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.FirstSide
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.SheetIsotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Page
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Belt
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SideTurns

/-!
# The first gap of a page

The side of the triangles in the first gap of a page and that of the strips there run on the belt of
the coupon and miss the middle of its right side.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.isTurned_gap`
-/

open Set Topology RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

open FieldTheoryResults.CutExterior FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

theorem le_abs_re_sub {r : ℕ} {z : ℂ} (h : z.re = -3 / 8 ∨ z.re = r - 5 / 8) (j : Fin r) :
    3 / 8 ≤ |z.re - (j : ℕ)| := by
  have hj : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.2
  have hj₀ : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rcases h with h | h <;> rw [h]
  · rw [abs_of_nonpos] <;> linarith
  · rw [abs_of_nonneg] <;> linarith

/-- The slots are far from the edge. -/
theorem le_norm_of_couponRamp {r : ℕ} {z : ℂ} (hz : z ∈ couponPage r) (h : couponRamp r z = 0)
    (j : Fin r) : 1 / 8 ≤ ‖z - (j : ℕ)‖ := by
  rcases or_assoc.2 ((couponRamp_eq_zero_iff_edge hz).1 h) with h | h
  · refine le_trans ((by norm_num : (1 / 8 : ℝ) ≤ 3 / 8).trans ?_) (Complex.abs_re_le_norm _)
    simpa using le_abs_re_sub h j
  · simpa [h] using Complex.abs_im_le_norm (z - (j : ℕ))

/-- The push fixes the edge of the rectangle of a coupon at half its height. -/
theorem localPush_of_couponRamp {r : ℕ} {z : ℂ} (hz : z ∈ couponPage r) (h : couponRamp r z = 0) :
    localPush r (z, 0) = (z, 0) := by
  rcases or_assoc.2 ((couponRamp_eq_zero_iff_edge hz).1 h) with h | h
  · have ht : timeDist (0 : ℝ) = 0 := by simp [timeDist]
    rw [localPush, squareRow_eq_self fun j => ?_, lowerMove_spreadMove ht]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, (spreadMove_zero ht).1, Complex.natCast_re]
    exact le_trans (by norm_num) (le_abs_re_sub h j)
  · exact localPush_edge hz.1.1 hz.1.2 h

/-- **The edge of a sheet** is on the belt of the coupon at half its height. -/
theorem sheet_of_couponRamp (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    (h : couponRamp (Γ.size c) z = 0) : Γ.sheet c b z =
      Γ.coupon c (((z : ℂ).re + 3 / 8) / ((Γ.size c : ℝ) - 1 / 4), 1 / 2, -8 * (z : ℂ).im) := by
  have hfar := le_norm_of_couponRamp z.2 h
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  rw [Γ.sheet_of_forall_le c b fun j => le_trans (by rw [hw]; norm_num) (hfar j),
    narrowed_of_far fun j => lt_of_lt_of_le (by norm_num) (hfar j), h, zero_div, mul_zero,
    pushBox_apply, localPush_of_couponRamp z.2 h]
  simp [couponBox]

end FurtherTheorems.GraphHQFT.CutGraph

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

open FurtherTheorems.GraphHQFT (CutGraph)
open DefectTQFT.TetraSystem (edgeCurve)
open FurtherTheorems.GraphHQFT.Slide (bend bend_apply bend_of_one_le size mid)
open FieldTheoryResults.CutOpen (edge edge_mem edge_cases)
open FieldTheoryResults.CutExterior (stdFace cellTriangle couponRamp poleBox)

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

/-- The side of the triangles in the first gap is on the edge of the page and misses the middle of
its right side. -/
theorem stdFace_firstGap {r : ℕ} (hr : 0 < r) {j : Fin r} (hj : (j : ℕ) = 0)
    {q : stdSimplex ℝ (Fin 3)} (hq : q 1 = 0) :
    couponRamp r (stdFace hr (cellTriangle j 0) q) = 0 ∧
      ((stdFace hr (cellTriangle j 0) q : ℂ).im ≠ 0 ∨
        (stdFace hr (cellTriangle j 0) q : ℂ).re = -3 / 8) := by
  obtain rfl : j = ⟨0, hr⟩ := Fin.ext hj
  set s := FieldTheoryResults.CutExterior.wholeSegment hr
  have e : FieldTheoryResults.CutExterior.stdTri (cellTriangle ⟨0, hr⟩ 0) q = s.firstSide [] q :=
    FurtherTheorems.GraphHQFT.stdTri_cellTriangle hr _ 0 q
  refine ⟨(FieldTheoryResults.CutExterior.couponRamp_stdMoved_eq_zero_iff hr _ q).2 ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, h, -⟩ := s.firstSide_spec [] hq
    rw [e]
    exact h
  · refine (s.movedPoint_firstSide [] hq _ e).imp_right fun h => h.trans ?_
    simp [s, FieldTheoryResults.CutExterior.wholeSegment]
    norm_num

/-- The strips in the first gap are on the belt. -/
theorem seatBlock_firstGap (c : Fin Γ.coupons) (b : Bool) {j : Fin (Γ.legs c false).length}
    (hj : (j : ℕ) = 0) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (z : ℝ) : ∃ x ∈ Icc (0 : ℝ) 1,
      (y = 1 → x = 0) ∧ seatBlock (h.leg c b j) b (1, y, z) = Γ.coupon c (x, 1 / 2, z) := by
  set l := h.leg c b j
  have hn : (Γ.legs c !b).length ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := h.2 c
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  have hw : way (l.2, false) 2 = (0, 1 / 2) := by
    have hl : (l.2.2 : ℕ) = 0 := hj
    rw [way, along_two, hl, Bool.toNat_false, add_zero, gap_zero]
    refine (congrArg (edgePoint b) (if_neg hn)).trans ?_
    rw [edgePoint_of_le_zero _ (by norm_num)]
    cases b <;> norm_num [level, outward]
  have hb : (b != l.2.1) = false := by cases b <;> rfl
  have hg := l.sectors.map_gap (l.2, false) y hy
  have hm := l.sectors.mapsTo (l.2, false) (x := (0, y)) ⟨by norm_num, hy⟩
  rw [hg, hw] at hm
  refine ⟨_, hm.1, ?_, ?_⟩
  · rintro rfl
    rw [AffineMap.lineMap_apply_one, bend_of_one_le]
    norm_num [size, mid, Prod.norm_def]
  · have e : (bend (AffineMap.lineMap (1 / 2, 1 / 2) ((0, 1 / 2) : ℝ × ℝ) y)).2 = 1 / 2 := by
      rw [bend_apply]
      simp [AffineMap.lineMap_apply]
    simp only [seatBlock, hb, sub_self, hg, hw, e]
    rfl

/-- **The first gap** of a page, on the left of a coupon. -/
theorem isTurned_gap (c : Fin Γ.coupons) (b : Bool) {j : Fin (Γ.legs c false).length}
    (hj : (j : ℕ) = 0) : h.IsTurned ⟨c, b, j, 0⟩ 0 2 := by
  have hp : ∀ d t, h.turn (.inl (c, d)) t ∈ Γ.coupon c '' belt true := fun d t =>
    mem_image_of_mem _ ⟨⟨FurtherProofs.HQFTComparison.poleBox_mem d,
      by cases d <;> norm_num [poleBox]⟩, rfl, .inr (by norm_num [poleBox, level])⟩
  refine ⟨Γ.coupon c '' belt true, ?_, isSimplyConnected_image_belt
    (h.cutGraph.continuousOn_coupon c) (h.cutGraph.injOn_coupon c) true,
    fun s => ⟨?_, ?_⟩, fun t => ⟨hp false t, hp true t⟩⟩
  · rw [← h.body_cutGraph, ← h.exterior_cutGraph, CutGraph.body_inter_exterior]
    rintro _ ⟨p, hp, rfl⟩
    exact .inl (mem_iUnion.2 ⟨c, mem_image_of_mem _
      ⟨hp.1.1, hp.1.2.imp_right (.imp_right (.imp_right .inl))⟩⟩)
  · obtain ⟨hR, hm⟩ := stdFace_firstGap (h.cutGraph.size_pos c) hj
      (FurtherTheorems.GraphHQFT.edgeCurve_zero_two s)
    refine (h.cutGraph.sheet_of_couponRamp c b hR).symm ▸ ?_
    set z := stdFace (h.cutGraph.size_pos c) (cellTriangle j 0) (edgeCurve 0 2 s)
    have hr : (0 : ℝ) < (h.cutGraph.size c : ℝ) - 1 / 4 := by
      have : (1 : ℝ) ≤ h.cutGraph.size c := Nat.one_le_cast.2 (h.cutGraph.size_pos c)
      linarith
    obtain ⟨⟨h₁, h₂⟩, h₃, -⟩ := z.2
    obtain ⟨h₄, h₅⟩ := abs_le.1 h₃
    refine mem_image_of_mem _ ⟨⟨⟨⟨div_nonneg (by linarith) hr.le,
      (div_le_one hr).2 (by linarith)⟩, by norm_num, by linarith, by linarith⟩, ?_⟩, rfl, ?_⟩
    · rcases (FieldTheoryResults.CutExterior.couponRamp_eq_zero_iff_edge z.2).1 hR with e | e | e
      · exact .inl (by norm_num [e])
      · exact .inr (.inl ((div_eq_one_iff_eq hr.ne').2 (by rw [e]; ring)))
      · exact .inr (.inr (((abs_eq (by norm_num)).1 e).imp (fun e => by norm_num [e])
          fun e => by norm_num [e]))
    · exact hm.imp (fun e => by simpa using e) fun e => by norm_num [e, level]
  · obtain ⟨ζ, hζ, e⟩ := h.exists_stripFace_eq s
    have hm := edge_mem hζ
    obtain ⟨x, hx, hx', e'⟩ := h.seatBlock_firstGap c b hj hm.1 (edge ζ).2
    have h₁ : ((2 * 1 - 1, edge ζ) : ℝ × ℝ × ℝ) = (1, (edge ζ).1, (edge ζ).2) :=
      Prod.ext (by norm_num) rfl
    rw [(e c b j).1, block_seat _ _ ⟨by norm_num, hm⟩ (by norm_num), h₁, e']
    refine mem_image_of_mem _ ⟨⟨⟨hx, by norm_num, hm.2⟩, ?_⟩, rfl, ?_⟩ <;>
      rcases edge_cases ζ with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact .inl (hx' (by rw [e]))
    · exact .inr (.inr (.inr (by rw [e])))
    · exact .inr (.inr (.inl (by rw [e])))
    · exact .inr (by norm_num [hx' (by rw [e]), level])
    · exact .inl (by norm_num [e])
    · exact .inl (by norm_num [e])

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
