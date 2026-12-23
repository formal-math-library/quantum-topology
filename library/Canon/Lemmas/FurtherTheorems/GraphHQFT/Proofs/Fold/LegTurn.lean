/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Front
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SideTurns

/-!
# The sides of triangles from a coupon to an arc

The side of a triangle of a page from the bottom of a coupon to the left end of a slit, that of the
triangle of the strip and the way of this end are on the viewer's half of a sheet.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.isTurned_leg`
-/

open Set RibbonGraphB
open HQFTExterior (arcOuter)
open FurtherTheorems.GraphHQFT (halfBox edgeCurve_apply map_rev_apply)
open FieldTheoryResults.CutExterior (im_stdFace_leg)
open DefectTQFT.TetraSystem (edgeCurve)
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright) (c : Fin Γ.coupons)
  (b : Bool) (j : Fin (Γ.legs c false).length)

/-- The side of the triangle of a strip from the coupon to the arc is in front of the strip. -/
theorem stripFace_leg (s : I) : h.stripFace ⟨c, b, j, 2⟩ (edgeCurve 0 1 s) =
    block ((h.leg c b j).tip, !b) (1 - s, 0, 1) := by
  have e : ∑ i, stdSimplex.map Fin.rev (edgeCurve (0 : Fin 3) 1 s) i • corner false false i =
      (1 - (s : ℝ), outward true) := by
    simp only [Fin.sum_univ_three, map_rev_apply, edgeCurve_apply]
    simp [corner, cornerBit, level, outward]
  have hr : rises ((h.leg c b j).tip, !b) = false := by
    rw [h.rises_leg]
    cases b <;> rfl
  refine Eq.trans (b := sheetFace ((h.leg c b j).tip, !b) (rises ((h.leg c b j).tip, !b)) false
    (stdSimplex.map Fin.rev (edgeCurve 0 1 s))) rfl ?_
  rw [hr]
  exact (congrArg (sheet _) e).trans (sheet_outward _ _ _)

/-- Points above the strips, on the long sides of the half of an arc next to the coupon. -/
theorem arc_mem_front {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox b) (hout : p ∈ arcOuter) (hz : 0 < p.2.2) :
    Γ.arc (h.leg c b j).tip.1 p ∈ h.cutGraph.front c b := by
  rw [← h.arc_sideArc c b j b, ← h.cutGraph.half_of_notMem (notMem_empty _)]
  exact h.cutGraph.half_mem_front c b j hp hout hz

/-- **The front of a strip** is on the viewer's half of the sheet. -/
theorem strip_mem_front (o : Bool) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    block ((h.leg c b j).tip, o) (s, 0, 1) ∈ h.cutGraph.front c b := by
  rcases le_total s (1 / 2) with hs | hs
  · rw [block_zero_arm _ _ hs, h.tip_leg_snd]
    have hl : AffineMap.lineMap (1 / 2) (level !b) (2 * s) ∈ Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _) ⟨by linarith, by linarith⟩
    refine h.arc_mem_front c b j ⟨⟨by norm_num, hl, by norm_num⟩, ?_⟩
      ⟨⟨by norm_num, hl, by norm_num⟩, by simp⟩ one_pos
    cases b <;> simp [AffineMap.lineMap_apply, level] <;> linarith
  · obtain ⟨q, hq, e⟩ := block_zero_seat (h.leg c b j) o hs h₁ (ζ := 1) (by norm_num)
    have hu : 2 - 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hv : (2 - 2 * s) * (2 - (2 - 2 * s)) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 (by linarith), by nlinarith [sq_nonneg (2 * s - 1)]⟩
    have hm : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        AffineMap.lineMap (1 / 2) x y ∈ Icc (0 : ℝ) 1 := fun hx hy =>
      (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) hx hy
    rw [e, hq]
    refine h.cutGraph.coupon_mem_front c b (hm (legPlace _ _).2.1 hv) (hm (level_mem _) hu) ?_
    cases b <;> simp [AffineMap.lineMap_apply, leg, level] <;> linarith

/-- **Legs**: from the front of a coupon to an end of a slit. -/
theorem isTurned_leg : h.IsTurned ⟨c, b, j, 2⟩ 0 1 := by
  have hold : ∀ s, h.cutGraph.cellFace ⟨c, b, j, 2⟩ (edgeCurve 0 1 s) ∈ h.cutGraph.front c b :=
    fun s => mem_image_of_mem _ (im_stdFace_leg (h.cutGraph.size_pos c) j s)
  refine ⟨h.cutGraph.front c b, ?_, h.cutGraph.isSimplyConnected_front c b,
    fun s => ⟨hold s, ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · rw [← h.body_cutGraph, ← h.exterior_cutGraph]
    exact h.cutGraph.front_subset c b
  · rw [h.stripFace_leg]
    exact h.strip_mem_front c b j _ (by linarith [s.2.2]) (by linarith [s.2.1])
  · have e := hold 0
    rw [(edgeCurve 0 1).source, h.cutGraph.cellFace_vertex] at e
    exact e
  · have e : h.turn (h.cutGraph.cellVertex ⟨c, b, j, 2⟩ 1) t = Γ.arc (h.leg c b j).tip.1
        (quarter false t) := congrFun (h.thick_strand_sideArc c b j) _
    obtain ⟨t₀, t₁⟩ := t.2
    have hz : 0 < min 1 (200 / 9999 + 2 * (t : ℝ)) := lt_min one_pos (by positivity)
    have hb : quarter false t ∈ FieldTheoryResults.SurgeryHQFT.box :=
      ⟨⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩, by norm_num [quarter], by
        exact (neg_one_lt_zero.trans hz).le, min_le_left _ _⟩
    rw [e]
    refine h.arc_mem_front c b j ⟨hb, by cases b <;> simp [quarter]⟩ ⟨hb, ?_⟩ hz
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · exact .inl (max_eq_left (by linarith))
    · exact .inr (.inr (.inr (min_eq_left (by linarith))))

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
