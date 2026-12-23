/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner

/-!
# The degrees of curves along the sheets of a cut graph

The side of a triangle from the bottom of a coupon to the left end of a slit runs above the strips,
so it has the degree of the curves in the upper halves of the boxes to the base point of the strand.
The halves of the slit go round the middle of the strand on its two sides, so they differ by its
meridian.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.deg_leg`: to the left end of a slit.
* `FurtherTheorems.GraphHQFT.CutGraph.deg_lowerSlit`, `deg_upperSlit`: under and over the slit.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT (PathDegree)
open DefectTQFT.TetraSystem (edgeCurve)
open scoped unitInterval

universe w'

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

theorem coupon_notMem_of_mem_upperBox (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ upperBox) :
    Γ.coupon c p ∈ Γ.supportᶜ :=
  Γ.coupon_notMem c hp.1 hp.2.ne'

variable (r : Γ.Strand)

theorem thick_notMem_of_mem_upperBox {p : ℝ × ℝ × ℝ} (hp : p ∈ upperBox) :
    Γ.thick r p ∈ Γ.supportᶜ :=
  Γ.arc_notMem _ _ hp.1 hp.2.ne'

/-- The levels of a strand away from the coupons. -/
def freeLevels : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ (t = 0 → r.1.1 ∈ Γ.cut ∧ r.1.2 = false) ∧
    (t = 1 → r.1.1 ∈ Γ.cut ∧ r.1.2 = true)}

theorem half_mem_freeLevels : 1 / 2 ∈ Γ.freeLevels r :=
  ⟨by norm_num, by norm_num, by norm_num⟩

theorem slitLevel_mem_freeLevels : Γ.slitLevel r ∈ Γ.freeLevels r :=
  ⟨Γ.slitLevel_mem r, Γ.slitLevel_eq r⟩

theorem starConvex_freeLevels : StarConvex ℝ (1 / 2) (Γ.freeLevels r) := by
  rintro t ⟨⟨h₀, h₁⟩, h, h'⟩ p q hp hq hpq
  have ht := convex_Icc (0 : ℝ) 1 (show 1 / 2 ∈ Icc (0 : ℝ) 1 by norm_num) ⟨h₀, h₁⟩ hp hq hpq
  simp only [smul_eq_mul] at ht ⊢
  refine ⟨ht, fun e => h ?_, fun e => h' ?_⟩
  · obtain rfl : p = 0 := by nlinarith [mul_nonneg hq h₀]
    obtain rfl : q = 1 := by linarith
    linarith
  · obtain rfl : p = 0 := by nlinarith [mul_le_mul_of_nonneg_left h₁ hq]
    obtain rfl : q = 1 := by linarith
    linarith

theorem thick_notMem_of_mem_sidedBox {right : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sidedBox (Γ.freeLevels r) right) : Γ.thick r p ∈ Γ.supportᶜ := by
  rcases hp.2 with hz | ⟨hs, ht⟩
  · exact Γ.arc_notMem _ _ hp.1 hz
  · refine Γ.arc_notMem_beside _ _ hp.1 ?_ ht.2.1 ht.2.2
    cases right
    exacts [ne_of_lt hs, ne_of_gt hs]

/-- The middle of an arc, in its halves and in its strands. -/
theorem half_eq_thick (a : Γ.Arc) (e : Bool) (s z : ℝ) :
    Γ.half a e (s, 1 / 2, z) = Γ.thick (Γ.strand a e) (s, Γ.slitLevel (Γ.strand a e), z) := by
  rw [Γ.thick_strand, slitLevel]
  by_cases h : a ∈ Γ.cut
  · rw [Γ.half_of_mem h, strand, dif_pos h, if_pos h]
    cases e <;> norm_num [RibbonGraphB.level]
  · rw [Γ.half_of_notMem h, strand, dif_neg h, if_neg h]

/-- Away from the holes the viewer's half of a sheet is in the upper half of the coupon. -/
theorem sheet_mem_upperCoupon (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    (hz : (z : ℂ).im < 0)
    (h : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖) :
    Γ.sheet c b z ∈ Γ.coupon c '' upperBox := by
  obtain ⟨p, hp, e, h⟩ := Γ.exists_sheet_eq_coupon c b h
  exact ⟨p, ⟨hp, (pos_iff_neg_of_mul_neg (h hz.ne)).2 hz⟩, e.symm⟩

/-- Next to a hole it is in the upper half of the arc. -/
theorem sheet_mem_upperArc (c : Fin Γ.coupons) (b : Bool) {j : Fin (Γ.size c)}
    {z : couponPage (Γ.size c)} (hz : (z : ℂ).im < 0)
    (h : ‖(z : ℂ) - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2) :
    Γ.sheet c b z ∈ Γ.arc (Γ.sideArc c b j) b '' upperBox := by
  obtain ⟨p, hp, e, h⟩ := Γ.exists_sheet_eq_arc c b h
  exact ⟨p, ⟨hp, (pos_iff_neg_of_mul_neg (h hz.ne)).2 hz⟩, e.symm⟩

/-- **The viewer's half of a sheet is off the graph.** -/
theorem sheet_notMem (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    (hz : (z : ℂ).im < 0) : Γ.sheet c b z ∈ Γ.supportᶜ := by
  by_cases h : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖
  · obtain ⟨p, hp, e⟩ := Γ.sheet_mem_upperCoupon c b hz h
    exact e ▸ Γ.coupon_notMem_of_mem_upperBox c hp
  · push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨p, hp, e⟩ := Γ.sheet_mem_upperArc c b hz hj.le
    exact e ▸ Γ.arc_notMem _ _ hp.1 hp.2.ne'

/-- A side of a triangle off the graph, as a path between given points. -/
theorem exists_sidePath (y : Γ.Cell) (l l' : Fin 3)
    (h : ∀ s, Γ.cellFace y (edgeCurve l l' s) ∈ Γ.supportᶜ) {u v : ↥Γ.supportᶜ}
    (hu : (u : W.W) = Γ.corner (Γ.cellVertex y l))
    (hv : (v : W.W) = Γ.corner (Γ.cellVertex y l')) :
    ∃ q : Path u v, ∀ s, (q s : W.W) = Γ.cellFace y (edgeCurve l l' s) :=
  ⟨⟨⟨fun s => ⟨_, h s⟩, ((Γ.cellFace y).continuous.comp (edgeCurve l l').continuous).subtype_mk _⟩,
    Subtype.ext ((congrArg (Γ.cellFace y) (edgeCurve l l').source).trans
      ((Γ.cellFace_vertex y l).trans hu.symm)),
    Subtype.ext ((congrArg (Γ.cellFace y) (edgeCurve l l').target).trans
      ((Γ.cellFace_vertex y l').trans hv.symm))⟩, fun _ => rfl⟩

/-- The end of an arc on a coupon, in the half there. -/
theorem half_port (a : Γ.Arc) (e : Bool) (s z : ℝ) :
    Γ.half a e (s, cond e 0 1, z) = Γ.arc a e (s, cond e 0 1, z) := by
  by_cases h : a ∈ Γ.cut
  · rw [Γ.half_of_mem h]
    cases e <;> norm_num
  · exact Γ.half_of_notMem h e _

/-- **A half of a slit** is on its side of the middle of the strand. -/
theorem cellFace_slit_mem (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.size c)) (d : Bool) (s : I) :
    Γ.cellFace ⟨c, b, j, bif d then 1 else 2⟩
        (edgeCurve (bif d then 0 else 1) (bif d then 1 else 2) s) ∈
      Γ.thick (Γ.strand (Γ.sideArc c b j) b) ''
        sidedBox (Γ.freeLevels (Γ.strand (Γ.sideArc c b j) b)) (!d) := by
  set u := stdSimplexHomeomorphUnitInterval.symm s
  have hn : ‖slitOffset d u‖ = 1 / 20 := norm_slitOffset d u
  have hz := stdFace_edgeCurve_slit (Γ.size_pos c) j s d
  refine ⟨_, slit_mem_sidedBox b d u (Γ.slitLevel_mem_freeLevels _) (Γ.slitLevel_mem _), ?_⟩
  rw [← Γ.half_eq_thick]
  refine Eq.trans ?_ (Γ.sheet_of_le c b (j := j) (z := stdFace (Γ.size_pos c) _ _) (by
    rw [hz, add_sub_cancel_left, hn]
    norm_num [stripWidth])).symm
  rw [hz, add_sub_cancel_left, tubeBox, hn]
  norm_num

variable {G : Type w'} [Group G] (ν : PathDegree (↥Γ.supportᶜ) G)

theorem leftCurve_mem (s : I) :
    (Γ.cornerCurve (.inr (r, false)) s : W.W) ∈ Γ.thick r '' upperBox :=
  mem_image_of_mem _ (boxMix_mem_upperBox ⟨Γ.endPlace_mem r false, by norm_num [endPlace, endBox]⟩
    (q := (1 / 2, 1, 1)) ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩ s)

theorem rightCurve_mem (s : I) : (Γ.cornerCurve (.inr (r, true)) s : W.W) ∈
    Γ.thick r '' sidedBox (Γ.freeLevels r) true := by
  have h : (Γ.rightCurve r s : W.W) = _ := congrArg Subtype.val (Path.trans_apply _ _ s)
  change (Γ.rightCurve r s : W.W) ∈ _
  rw [h]
  split_ifs
  · exact mem_image_of_mem _ (boxMix_mem_sidedBox (Γ.slitLevel_mem_freeLevels r)
      (Γ.slitLevel_mem r) (endBox_mem true).2.2 ⟨by norm_num, le_rfl⟩ _)
  · exact mem_image_of_mem _ (upperBox_subset_sidedBox _ _ (boxMix_mem_upperBox
      (p := (1, Γ.slitLevel r, 1)) ⟨⟨by norm_num, Γ.slitLevel_mem r, by norm_num⟩, one_pos⟩
      (q := (1 / 2, 1, 1)) ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩ _))

/-- **Under a slit** from its left end to its right end. -/
theorem deg_lowerSlit {u v : ↥Γ.supportᶜ} (q : Path u v)
    (hu : (u : W.W) = Γ.corner (.inr (r, false))) (hv : (v : W.W) = Γ.corner (.inr (r, true)))
    (hq : ∀ t, (q t : W.W) ∈ Γ.thick r '' sidedBox (Γ.freeLevels r) true) :
    ν.deg q * ν.deg (Γ.cornerCurve (.inr (r, true))) =
      ν.deg (Γ.cornerCurve (.inr (r, false))) := by
  rw [← ν.deg_eq_of_apply_eq ((Γ.cornerCurve (.inr (r, true))).cast (Subtype.ext hv) rfl)
    (Γ.cornerCurve (.inr (r, true))) fun _ => rfl, ← ν.deg_trans]
  refine deg_eq_of_mem_box ν (Γ.continuousOn_arc _ _) (Γ.injOn_arc _ _) (starConvex_sidedBox
    (Γ.starConvex_freeLevels r) (Γ.half_mem_freeLevels r) true) (fun _ h => h.1)
    (fun _ => Γ.thick_notMem_of_mem_sidedBox r) _ _ (Subtype.ext hu) rfl (fun t => ?_) fun t =>
      image_mono (upperBox_subset_sidedBox _ _) (Γ.leftCurve_mem r t)
  rw [Path.trans_apply]
  split_ifs
  exacts [hq _, Γ.rightCurve_mem r _]

/-- **Over a slit and back under it is the meridian**, seen from the base point of the strand. -/
theorem deg_upperSlit {u v m : ↥Γ.supportᶜ} (q q' : Path u v)
    (hu : (u : W.W) = Γ.corner (.inr (r, false))) (hv : (v : W.W) = Γ.corner (.inr (r, true)))
    (hq : ∀ t, (q t : W.W) ∈ Γ.thick r '' sidedBox (Γ.freeLevels r) false)
    (hq' : ∀ t, (q' t : W.W) ∈ Γ.thick r '' sidedBox (Γ.freeLevels r) true)
    (p : Path (Γ.strandBase r) m) (hp : ∀ s : I, (p s : W.W) = Γ.thick r (1 / 2, 1 - s / 2, 1))
    (l : Path m m) (hl : ∀ s : I, (l s : W.W) = Γ.thick r (meridianLoop s)) :
    ν.deg q = ν.deg (Γ.cornerCurve (.inr (r, false))) * (ν.deg p * ν.deg l * (ν.deg p)⁻¹) *
      (ν.deg (Γ.cornerCurve (.inr (r, false))))⁻¹ * ν.deg q' := by
  let c : Path u (Γ.strandBase r) := (Γ.cornerCurve (.inr (r, false))).cast (Subtype.ext hu) rfl
  have key := deg_over_slit ν (Γ.continuousOn_arc _ _) (Γ.injOn_arc _ _)
    (Γ.starConvex_freeLevels r) (Γ.half_mem_freeLevels r)
    (fun _ _ => Γ.thick_notMem_of_mem_sidedBox r) q q' hq hq' (Γ.endPlace_mem r true)
    (by norm_num [endPlace, endBox]) hv (c.trans p) (fun t => ?_) l hl
  · rw [key, ν.deg_trans, ν.deg_eq_of_apply_eq c (Γ.cornerCurve (.inr (r, false))) fun _ => rfl]
    group
  · rw [Path.trans_apply]
    split_ifs
    · exact Γ.leftCurve_mem r _
    · refine (fun τ : I => ?_ : ∀ τ : I, (p τ : W.W) ∈ Γ.thick r '' upperBox) _
      exact ⟨_, ⟨⟨by norm_num, ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩, by norm_num⟩,
        one_pos⟩, (hp τ).symm⟩

/-- **From the bottom of a coupon to the left end of a slit**, on either sheet: curves in the upper
halves of the boxes to the port and on to the base point of the strand. -/
theorem deg_leg (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.size c)) {u v i : ↥Γ.supportᶜ}
    (q : Path u v) (hv : (v : W.W) = Γ.corner (.inr (Γ.strand (Γ.sideArc c b j) b, false)))
    (hq : ∀ s, (q s : W.W) = Γ.cellFace ⟨c, b, j, 2⟩ (edgeCurve 0 1 s))
    (hi : (i : W.W) = Γ.arc (Γ.sideArc c b j) b (1 / 2, cond b 0 1, 1))
    (l : Path u i) (hl : ∀ t, (l t : W.W) ∈ Γ.coupon c '' upperBox)
    (m : Path i (Γ.strandBase (Γ.strand (Γ.sideArc c b j) b)))
    (hm : ∀ t, (m t : W.W) ∈ Γ.arc (Γ.sideArc c b j) b '' upperBox) :
    ν.deg q * ν.deg (Γ.cornerCurve (.inr (Γ.strand (Γ.sideArc c b j) b, false))) =
      ν.deg l * ν.deg m := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  let F : C(nearHalf (Γ.size c), ↥Γ.supportᶜ) :=
    ⟨fun z => ⟨Γ.sheet c b ⟨z, z.2.1⟩, Γ.sheet_notMem c b z.2.2⟩,
    ((Γ.sheet c b).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let γ : C(I, nearHalf (Γ.size c)) := ⟨fun s => ⟨_, (stdFace (Γ.size_pos c) (cellTriangle j 2)
      (edgeCurve 0 1 s)).2, im_stdFace_leg (Γ.size_pos c) j s⟩, Continuous.subtype_mk
      (continuous_subtype_val.comp ((stdFace (Γ.size_pos c) (cellTriangle j 2)).continuous.comp
        (edgeCurve (0 : Fin 3) 1).continuous)) _⟩
  rw [← ν.deg_eq_of_apply_eq ((Γ.cornerCurve (.inr (Γ.strand (Γ.sideArc c b j) b, false))).cast
    (Subtype.ext hv) rfl) (Γ.cornerCurve (.inr (Γ.strand (Γ.sideArc c b j) b, false))) fun _ => rfl]
  refine deg_nearHalf ν j (F := F) (Γ.continuousOn_coupon c) (Γ.injOn_coupon c)
    (fun _ => Γ.coupon_notMem_of_mem_upperBox c) (Γ.continuousOn_arc _ b) (Γ.injOn_arc _ b)
    (fun _ h => Γ.arc_notMem _ _ h.1 h.2.ne')
    (fun z => Γ.sheet_mem_upperCoupon c b (z := ⟨z, z.2.1⟩) z.2.2)
    (fun z => Γ.sheet_mem_upperArc c b (z := ⟨z, z.2.1⟩) z.2.2) γ ?_ ?_ q
    (fun s => Subtype.ext (hq s)) (fun z hz => Subtype.ext ?_) l hl m hm _ fun t => ?_
  · exact (congrArg (fun y => (stdFace (Γ.size_pos c) (cellTriangle j 2) y : ℂ))
      (Path.source _)).trans (coe_stdFace_vertex (Γ.size_pos c) j 2 0)
  · exact (congrArg (fun y => (stdFace (Γ.size_pos c) (cellTriangle j 2) y : ℂ))
      (Path.target _)).trans (coe_stdFace_vertex (Γ.size_pos c) j 2 1)
  · have hn : ‖((-(9 / 160) : ℝ) : ℂ) * Complex.I‖ = 9 / 160 := by simp
    have hsq : squared (((-(9 / 160) : ℝ) : ℂ) * Complex.I) = ⟨0, -(1 / 8)⟩ := by
      apply Complex.ext <;> norm_num [squared]
    have ht : tubeBox b ((z : ℂ) - (j : ℕ)) = (1 / 2, cond b 0 1, 1) := by
      rw [hz, add_sub_cancel_left, tubeBox, hsq, hn, hw]
      cases b <;> norm_num [sheetSign]
    show Γ.sheet c b ⟨z, z.2.1⟩ = _
    rw [Γ.sheet_of_le c b (j := j) (by
      show ‖(z : ℂ) - _‖ ≤ _
      rw [hz, add_sub_cancel_left, hn, hw]
      norm_num), show tubeBox b _ = _ from ht, hi, Γ.half_port]
  · rw [← Γ.thick_strand]
    exact Γ.leftCurve_mem _ t

end FurtherTheorems.GraphHQFT.CutGraph

end
