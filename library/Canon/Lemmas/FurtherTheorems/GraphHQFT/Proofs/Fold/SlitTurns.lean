/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Curves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Belt
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SideTurns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Region

/-!
# The sides of a slit and those of a strip over the middle of an arc

The two halves of the slit of a page run along the belt of an arc between its left and its right
side, the ends of the two sheets along the strip between the front and the back.  Each half of the
slit is moved to the end of a sheet on the belt without the middle of one side.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.isTurned_lowerSlit`
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.isTurned_upperSlit`
-/

open Set RibbonGraphB
open HQFTExterior (arcOuter)
open FurtherTheorems.GraphHQFT (CutGraph)
open FieldTheoryResults.SurgeryHQFT (box)
open DefectTQFT.TetraSystem (edgeCurve)
open FieldTheoryResults.CutExterior
open FieldTheoryResults.CutOpen (edge edge_cases edge_mem)
open DefectTQFT.SurgeryHQFT.OpenBook (Model.chord Model.slitDir)
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

theorem quarter_mem_belt (right κ : Bool) (t : I) : quarter right t ∈ belt κ := by
  obtain ⟨h₀, h₁⟩ := t.2
  rcases max_cases (0 : ℝ) (t - 1 / 2) with h | h <;>
    rcases min_cases (1 : ℝ) (200 / 9999 + 2 * t) with h' | h' <;>
    cases right <;> simp only [quarter, cond_true, cond_false, belt, arcOuter, box, h.1, h'.1] <;>
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, rfl, .inl ?_⟩ <;> try norm_num <;> try linarith

/-- A half of the slit of a page about the middle of an arc. -/
theorem exists_cellFace_slit (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length)
    (κ : Bool) (t : I) : ∃ s z : ℝ, ((s, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ arcOuter ∧
      (bif κ then 9999 * z + 200 * (2 * s - 1) ≤ 0 else 0 ≤ 9999 * z + 200 * (2 * s - 1)) ∧
      h.cutGraph.cellFace ⟨c, b, j, bif κ then 1 else 2⟩
        (edgeCurve (bif κ then 0 else 1) (bif κ then 1 else 2) t) =
          h.cutGraph.thick (h.cutGraph.strand (h.cutGraph.sideArc c b j) b) (s, 1 / 2, z) := by
  set u := stdSimplexHomeomorphUnitInterval.symm t
  set o := slitOffset κ u with ho
  have hn : ‖o‖ = 1 / 20 := norm_slitOffset κ u
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hz := stdFace_edgeCurve_slit (h.cutGraph.size_pos c) j t κ
  have hb : tubeBox b o = (1 / 2 + 4 * (squared o).re, 1 / 2, -8 * (squared o).im) := by
    rw [tubeBox, hn, sub_self, zero_div, mul_zero, add_zero]
  have hp := tubeBox_mem_arcOuter b hn.ge (by rw [hn, hw]; norm_num)
  rw [hb] at hp
  refine ⟨_, _, hp, ?_, ?_⟩
  · set w := bif κ then Model.chord ((u 1 - u 0) / 20) else -Model.chord ((u 1 - u 0) / 20)
    have h₀ : 0 ≤ Model.chord ((u 1 - u 0) / 20) := Real.sqrt_nonneg _
    have hm : 0 < 1 / (8 * max |o.re| |o.im|) := by
      refine div_pos one_pos (mul_pos (by norm_num) ?_)
      rw [lt_max_iff, abs_pos, abs_pos]
      by_contra hne
      push Not at hne
      rw [show o = 0 from Complex.ext hne.1 hne.2, norm_zero] at hn
      norm_num at hn
    have e : 9999 * o.im - 200 * o.re = 10001 * w := by
      simp only [ho, slitOffset, Model.slitDir, Complex.mul_re, Complex.mul_im]
      ring
    have e' : 9999 * (-8 * (squared o).im) + 200 * (2 * (1 / 2 + 4 * (squared o).re) - 1) =
        -(8 * 10001 * w) * (1 / (8 * max |o.re| |o.im|)) := by
      simp only [squared, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      linear_combination -8 * (1 / (8 * max |o.re| |o.im|)) * e
    rw [e']
    cases κ
    · exact mul_nonneg (by simp only [w, cond_false]; linarith) hm.le
    · exact mul_nonpos_of_nonpos_of_nonneg (by simp only [w, cond_true]; linarith) hm.le
  · have hl : h.cutGraph.slitLevel (h.cutGraph.strand (h.cutGraph.sideArc c b j) b) = 1 / 2 :=
      if_neg (notMem_empty _)
    have e := h.cutGraph.half_eq_thick (h.cutGraph.sideArc c b j) b (1 / 2 + 4 * (squared o).re)
      (-8 * (squared o).im)
    rw [hl] at e
    refine Eq.trans ?_ e
    refine (h.cutGraph.sheet_of_le c b (j := j) (z := stdFace (h.cutGraph.size_pos c) _ _) (by
      rw [hz, add_sub_cancel_left, ← ho, hn, hw]
      norm_num)).trans ?_
    rw [hz, add_sub_cancel_left, ← hb]

/-- The end of a sheet of a strip over the middle of an arc. -/
theorem exists_stripFace_slit (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length)
    (κ : Bool) (t : I) : ∃ s z : ℝ, ((s, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ arcOuter ∧
      (bif κ then s ≤ 1 / 2 else 1 / 2 ≤ s) ∧
      h.stripFace ⟨c, b, j, bif κ then 1 else 2⟩
        (edgeCurve (bif κ then 0 else 1) (bif κ then 1 else 2) t) =
          h.cutGraph.thick (h.cutGraph.strand (h.cutGraph.sideArc c b j) b) (s, 1 / 2, z) := by
  rw [h.thick_strand_sideArc]
  set o : Bool := bif κ then b else !b with ho
  have hρ : rises ((h.leg c b j).tip, o) = κ := by
    rw [h.rises_leg, ho]
    cases κ <;> cases b <;> rfl
  obtain ⟨ζ, hζ, e⟩ : ∃ ζ ∈ Icc (-1 : ℝ) 1, h.stripFace ⟨c, b, j, bif κ then 1 else 2⟩
      (edgeCurve (bif κ then 0 else 1) (bif κ then 1 else 2) t) =
        sheet ((h.leg c b j).tip, o) (0, ζ) := by
    set q := stdSimplex.map Fin.rev
      (edgeCurve (bif κ then (0 : Fin 3) else 1) (bif κ then 1 else 2) t) with hq
    refine ⟨(∑ i, q i • corner κ false i).2, (((convex_Icc (0 : ℝ) 1).prod
      (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2 fun i _ =>
        corner_mem κ false i).2, ?_⟩
    have e : ∑ i, q i • corner κ false i = (0, (∑ i, q i • corner κ false i).2) := by
      refine Prod.ext ?_ rfl
      have h₀ : q (bif κ then 0 else 2) = 0 := by
        refine (FurtherTheorems.GraphHQFT.map_rev_apply _ _).trans
          ((FieldTheoryResults.Orbifold.map_coord _ _ _).trans ?_)
        cases κ <;> simp
      cases κ <;> simp only [cond_true, cond_false] at h₀ <;>
        simp [Fin.sum_univ_three, h₀, corner, cornerBit, level]
    rw [← e]
    have e' := congrArg (fun ρ => sheet ((h.leg c b j).tip, o) (∑ i, q i • corner ρ false i)) hρ
    cases κ <;> exact e'
  rw [e, sheet, block_arm _ _ (by norm_num), armBlock]
  have ho' : outward (o == (h.leg c b j).tip.2) = bif κ then -1 else 1 := by
    rw [h.tip_leg_snd, ho]
    cases κ <;> cases b <;> norm_num [outward]
  refine ⟨1 / 2 + (bif κ then -1 else 1) * ((edge ζ).1 / 2), (edge ζ).2, ?_, ?_, ?_⟩
  · obtain ⟨⟨h₀, h₁⟩, h₂⟩ := edge_mem hζ
    refine ⟨⟨?_, by norm_num, h₂⟩, ?_⟩
    · cases κ <;> constructor <;> simp only [cond_true, cond_false] <;> linarith
    · rcases edge_cases ζ with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> cases κ <;> norm_num
  · have h₀ := (edge_mem hζ).1.1
    cases κ <;> simp only [cond_true, cond_false] <;> linarith
  · rw [ho', mul_zero, AffineMap.lineMap_apply_zero]
    rfl

/-- **Half a slit** and the end of a sheet are on the belt without the middle of one side. -/
theorem isTurned_slit (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) (κ : Bool) :
    h.IsTurned ⟨c, b, j, bif κ then 1 else 2⟩ (bif κ then 0 else 1) (bif κ then 1 else 2) := by
  set r := h.cutGraph.strand (h.cutGraph.sideArc c b j) b
  refine ⟨h.cutGraph.thick r '' belt κ, ?_, isSimplyConnected_image_belt
    (h.cutGraph.continuousOn_arc _ _) (h.cutGraph.injOn_arc _ _) κ, fun t => ⟨?_, ?_⟩, fun t => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [← h.body_cutGraph, ← h.exterior_cutGraph]
    exact CutGraph.Halves.thick_mem_exterior r hp.1
  · obtain ⟨s, z, hp, hs, e⟩ := h.exists_cellFace_slit c b j κ t
    refine e ▸ mem_image_of_mem _ ⟨hp, rfl, not_and_or.1 ?_⟩
    rintro ⟨rfl : z = 0, rfl⟩
    cases κ <;> norm_num [level] at hs
  · obtain ⟨s, z, hp, hs, e⟩ := h.exists_stripFace_slit c b j κ t
    refine e ▸ mem_image_of_mem _ ⟨hp, rfl, .inr ?_⟩
    rintro rfl
    cases κ <;> norm_num [level] at hs
  · cases κ
    · exact ⟨mem_image_of_mem _ (quarter_mem_belt false _ t),
        mem_image_of_mem _ (quarter_mem_belt true _ t)⟩
    · exact ⟨mem_image_of_mem _ (quarter_mem_belt false _ t),
        mem_image_of_mem _ (quarter_mem_belt true _ t)⟩

/-- **Slits**, from below. -/
theorem isTurned_lowerSlit (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) :
    h.IsTurned ⟨c, b, j, 2⟩ 1 2 :=
  h.isTurned_slit c b j false

/-- **Slits**, from above. -/
theorem isTurned_upperSlit (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) :
    h.IsTurned ⟨c, b, j, 1⟩ 0 1 :=
  h.isTurned_slit c b j true

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
