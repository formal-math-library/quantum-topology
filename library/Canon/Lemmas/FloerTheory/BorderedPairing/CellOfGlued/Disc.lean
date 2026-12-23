/-
The disc in the diagram of a polygon cut at the neck.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Cut
import Canon.Lemmas.Jordan.SchoenfliesTheorem

/-!
# The disc of a cut polygon

The part of a polygon outside the circle of radius `5/8`, completed by stretching its band onto
the sector of the chord, is the image of a closed disc in the diagram.  It is parametrised so
that on the arc of the polygon outside it is the polygon, up to moving points along the rays at
the ends of the chord, and the rest of the circle runs along those rays through the puncture.

## Main definitions

* `FloerTheory.BorderedPairing.pushIn`: the stretch of the band in the diagram.

## Main results

* `FloerTheory.BorderedPairing.ChordAt.exists_disc`: the disc.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
  FloerAnalysis.Cells
open FloerAnalysis.NICE (circlePoint arc norm_circlePoint circlePoint_ne circlePoint_add_two_pi
  continuous_circlePoint exists_circlePoint_eq)

noncomputable section

namespace FloerTheory.BorderedPairing

open CutBand

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

open Classical in
/-- The band of a chord between the radii `5/8` and `3/4` stretched onto its sector, the other
points fixed. -/
def pushIn (H : AnalyticBorderedDiagram Z) (c : Fin (4 * k) × Fin (4 * k)) (x : H.Surface) :
    H.Surface :=
  if x ∈ H.endChart.source ∧
      H.endChart x ∈ band (chordMid H c) (chordHalf H c) (5 / 8) (3 / 4) then
    H.endChart.symm (stretch (chordMid H c) (chordHalf H c) (H.endChart x)) else x

/-- The points off the open disc of radius `3/4` are fixed. -/
theorem pushIn_of_not {c : Fin (4 * k) × Fin (4 * k)} (hh : 0 < chordHalf H c) {x : H.Surface}
    (hx : ¬ (x ∈ H.endChart.source ∧ ‖H.endChart x‖ < 3 / 4)) : pushIn H c x = x := by
  unfold pushIn
  split_ifs with hc
  · rw [stretch_of_norm_eq hh (le_antisymm hc.2.1.2 (not_lt.1 fun h => hx ⟨hc.1, h⟩)),
      H.endChart.left_inv hc.1]
  · rfl

/-- The vertex of the chart is the puncture. -/
theorem symm_zero (H : AnalyticBorderedDiagram Z) : H.endChart.symm 0 = H.puncture := by
  rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]

/-- The norm of the coordinate is below one. -/
theorem norm_chart_lt {x : H.Surface} (hx : x ∈ H.endChart.source) : ‖H.endChart x‖ < 1 :=
  mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hx)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {n : ℕ}
  {P : CurvePair Y n} {f : Y → ℤ} {c : Fin (4 * k) × Fin (4 * k)}
  {ι : OpenPartialHomeomorph H.Surface Y} {d : ℂ → Y}

/-- A cut out part of the circle joined by an arc carries a map of the closed disc that is the
identity on the part kept. -/
theorem exists_reparam {s t : ℝ} (hst : s < t) (hts : t < s + 2 * π) {L : Set ℂ}
    (hL : Jordan.IsArc L (circlePoint s) (circlePoint t))
    (hLU : L ⊆ ball 0 1 ∪ {circlePoint s, circlePoint t})
    (hJ : Jordan.IsJordanCurve (arc s t ∪ L)) :
    ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' ball 0 1 = Jordan.inside (arc s t ∪ L) ∧
      G '' closedBall 0 1 = Jordan.cell (arc s t ∪ L) ∧
      (∀ u ∈ Icc s t, G (circlePoint u) = circlePoint u) ∧
      (∀ u ∈ Icc t (s + 2 * π), G (circlePoint u) ∈ L) ∧
      ∀ z ∈ L, z ∈ ball (0 : ℂ) 1 → ∃ u ∈ Ioo t (s + 2 * π), G (circlePoint u) = z := by
  classical
  have harcL : ∀ z ∈ arc s t, z ∈ L → z = circlePoint s ∨ z = circlePoint t := fun z hz hzL => by
    rcases hLU hzL with h | h
    · obtain ⟨u, -, rfl⟩ := hz
      exact absurd (mem_ball_zero_iff.1 h) (norm_circlePoint u).ge.not_gt
    · exact h
  obtain ⟨γ, hγc, hγi, hγL, hγ0, hγ1⟩ := hL
  set τ : ℂ → ℝ := Function.invFunOn γ (Icc 0 1)
  have hτ : ∀ x ∈ Icc (0 : ℝ) 1, τ (γ x) = x := fun x hx => hγi.leftInvOn_invFunOn hx
  set A : ℂ → ℝ := fun z => t + (1 - τ z) * (s + 2 * π - t)
  set g : ℂ → ℂ := fun z => if z ∈ arc s t then z else circlePoint (A z)
  have hgA : ∀ z ∈ L, g z = circlePoint (A z) := fun z hz => by
    by_cases hz' : z ∈ arc s t
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      rcases harcL z hz' hz with rfl | rfl
      · rw [show g (circlePoint s) = circlePoint s from if_pos hz']
        simp only [A, ← hγ0, hτ 0 h0, sub_zero, one_mul, add_sub_cancel]
        rw [hγ0, circlePoint_add_two_pi]
      · rw [show g (circlePoint t) = circlePoint t from if_pos hz']
        simp only [A, ← hγ1, hτ 1 h1, sub_self, zero_mul, add_zero]
    · exact if_neg hz'
  have hAmem : ∀ z ∈ L, A z ∈ Icc t (s + 2 * π) := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hγL.symm ▸ hz
    simp only [A, hτ x hx]
    constructor <;> nlinarith [hx.1, hx.2]
  have hAinj : InjOn A L := fun z hz w hw he => by
    obtain ⟨x, hx, rfl⟩ := hγL.symm ▸ hz
    obtain ⟨y, hy, rfl⟩ := hγL.symm ▸ hw
    simp only [A, hτ x hx, hτ y hy] at he
    rw [show x = y by nlinarith]
  obtain ⟨hun, hint⟩ := arc_union_inter hst hts
  have hgc : ContinuousOn g (arc s t ∪ L) := by
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr fun z hz => if_pos hz) ?_
      (isArc_arc hst hts).isCompact.isClosed ?_
    · refine ContinuousOn.congr ?_ hgA
      have hτc : ContinuousOn τ L :=
        hγL ▸ Jordan.continuousOn_invFunOn isCompact_Icc hγc hγi
      exact continuous_circlePoint.comp_continuousOn
        (continuousOn_const.add ((continuousOn_const.sub hτc).mul continuousOn_const))
    · rw [← hγL]
      exact (isCompact_Icc.image_of_continuousOn hγc).isClosed
  have hginj : InjOn g (arc s t ∪ L) := by
    have key : ∀ z ∈ arc s t, ∀ w ∈ L, g z = g w → z = w := fun z hz w hw he => by
      rw [show g z = z from if_pos hz, hgA w hw] at he
      have hzI : z ∈ ({circlePoint s, circlePoint t} : Set ℂ) :=
        hint ▸ ⟨hz, A w, hAmem w hw, he.symm⟩
      obtain ⟨x, hx, rfl⟩ := hγL.symm ▸ hw
      have hA' : A (γ x) = t + (1 - x) * (s + 2 * π - t) := by simp only [A, hτ x hx]
      have hm := hAmem _ (mem_image_of_mem γ hx |> fun h => hγL ▸ h)
      rcases hzI with rfl | rfl
      · rcases hm.2.eq_or_lt with h' | h'
        · rw [hA'] at h'
          rw [show x = 0 by nlinarith, hγ0]
        · exact absurd he (circlePoint_ne (by linarith [hm.1]) h')
      · rcases hm.1.eq_or_lt with h' | h'
        · rw [hA'] at h'
          rw [show x = 1 by nlinarith, hγ1]
        · exact absurd he (circlePoint_ne h' (by linarith [hm.2]))
    rintro z (hz | hz) w (hw | hw) he
    · rwa [show g z = z from if_pos hz, show g w = w from if_pos hw] at he
    · exact key z hz w hw he
    · exact (key w hw z hz he.symm).symm
    · rw [hgA z hz, hgA w hw] at he
      refine hAinj hz hw ?_
      by_contra hne
      have hz' := hAmem z hz
      have hw' := hAmem w hw
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact circlePoint_ne h' (by linarith [hz'.1, hw'.2]) he
      · exact circlePoint_ne h' (by linarith [hw'.1, hz'.2]) he.symm
  have hgsurj : ∀ u ∈ Icc t (s + 2 * π), ∃ z ∈ L, g z = circlePoint u := fun u hu => by
    set x := 1 - (u - t) / (s + 2 * π - t)
    have hx : x ∈ Icc (0 : ℝ) 1 := by
      simp only [x]
      constructor
      · rw [sub_nonneg, div_le_one (by linarith)]
        linarith [hu.2]
      · have : 0 ≤ (u - t) / (s + 2 * π - t) := div_nonneg (by linarith [hu.1]) (by linarith)
        linarith
    refine ⟨γ x, hγL ▸ mem_image_of_mem γ hx, ?_⟩
    rw [hgA _ (hγL ▸ mem_image_of_mem γ hx)]
    simp only [A, hτ x hx, x, sub_sub_cancel]
    rw [div_mul_cancel₀ _ (by linarith : s + 2 * π - t ≠ 0), add_sub_cancel]
  have hgimg : g '' (arc s t ∪ L) = sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz | hz, rfl⟩
      · exact hun ▸ Or.inl ((show g z = z from if_pos hz).symm ▸ hz)
      · exact hgA z hz ▸ mem_sphere_zero_iff_norm.2 (norm_circlePoint _)
    · rw [← hun]
      rintro _ (hz | ⟨u, hu, rfl⟩)
      · exact ⟨_, .inl hz, if_pos hz⟩
      · obtain ⟨z, hz, he⟩ := hgsurj u hu
        exact ⟨z, .inr hz, he⟩
  obtain ⟨F, hFc, hFi, hFimg, hFeq⟩ := Jordan.exists_homeomorph_cell (J' := sphere (0 : ℂ) 1) hJ
    ⟨fun u => (u : ℂ), continuous_subtype_val, Subtype.val_injective, Subtype.range_coe⟩
    hgc hginj hgimg
  set J := arc s t ∪ L
  have hins : Jordan.inside (sphere (0 : ℂ) 1) = ball 0 1 := Jordan.inside_sphere one_pos
  have hcell : F '' Jordan.cell J = closedBall 0 1 := by
    rw [hFimg, Jordan.cell, hins, ball_union_sphere]
  set G : ℂ → ℂ := Function.invFunOn F (Jordan.cell J)
  have hGeq : ∀ z ∈ Jordan.cell J, G (F z) = z := fun z hz => hFi.leftInvOn_invFunOn hz
  refine ⟨G, hcell ▸ Jordan.continuousOn_invFunOn hJ.isCompact_cell hFc hFi, fun z hz w hw he => ?_,
    ?_, ?_, fun u hu => ?_, fun u hu => ?_, fun z hz hzb => ?_⟩
  · obtain ⟨z', hz', rfl⟩ := hcell.symm ▸ hz
    obtain ⟨w', hw', rfl⟩ := hcell.symm ▸ hw
    rw [hGeq z' hz', hGeq w' hw'] at he
    rw [he]
  · have hFJ : F '' J = sphere 0 1 := (hFeq.image_eq).trans hgimg
    have hFin : F '' Jordan.inside J = ball 0 1 := by
      have h' : Jordan.cell J \ J = Jordan.inside J := by
        ext z
        exact ⟨fun hz => hz.1.resolve_right hz.2, fun hz => ⟨.inl hz, hz.1⟩⟩
      rw [← h', hFi.image_sdiff_subset (Jordan.subset_cell J), hcell, hFJ, closedBall_sdiff_sphere]
    rw [← hFin, image_image]
    exact (image_congr fun z hz => hGeq z (Jordan.inside_subset_cell J hz)).trans (image_id _)
  · rw [← hcell, image_image]
    exact (image_congr fun z hz => hGeq z hz).trans (image_id _)
  · have hu' : circlePoint u ∈ J := .inl ⟨u, hu, rfl⟩
    rw [show circlePoint u = F (circlePoint u) from
      ((hFeq hu').trans (if_pos ⟨u, hu, rfl⟩)).symm, hGeq _ (Jordan.subset_cell J hu')]
    exact ((hFeq hu').trans (if_pos ⟨u, hu, rfl⟩)).symm
  · obtain ⟨z, hz, he⟩ := hgsurj u hu
    rw [← he, ← hFeq (.inr hz), hGeq z (Jordan.subset_cell J (.inr hz))]
    exact hz
  · have hz' : g z = circlePoint (A z) := hgA z hz
    have hm := hAmem z hz
    have hback : G (circlePoint (A z)) = z := by
      rw [← hz', ← hFeq (.inr hz), hGeq z (Jordan.subset_cell J (.inr hz))]
    refine ⟨A z, ⟨lt_of_le_of_ne hm.1 fun h' => ?_, lt_of_le_of_ne hm.2 fun h' => ?_⟩, hback⟩
    · rw [← h'] at hback
      have ht : circlePoint t ∈ arc s t := ⟨t, right_mem_Icc.2 hst.le, rfl⟩
      have : g (circlePoint t) = g z := by
        rw [show g (circlePoint t) = circlePoint t from if_pos ht, hz', h']
      rw [← hginj (.inl ht) (.inr hz) this, mem_ball_zero_iff, norm_circlePoint] at hzb
      exact lt_irrefl _ hzb
    · have ht : circlePoint s ∈ arc s t := ⟨s, left_mem_Icc.2 hst.le, rfl⟩
      have : g (circlePoint s) = g z := by
        rw [show g (circlePoint s) = circlePoint s from if_pos ht, hz', h', circlePoint_add_two_pi]
      rw [← hginj (.inl ht) (.inr hz) this, mem_ball_zero_iff, norm_circlePoint] at hzb
      exact lt_irrefl _ hzb

namespace ChordAt

variable (h : ChordAt H ι P f c)
include h

/-- A point outside of the polygon in the chart is in the band, and pushed into the sector. -/
theorem chart_mem_band {x : H.Surface} (hx : x ∈ outerClosed H) (hK : ι x ∈ P.polygonSet f)
    (hs : x ∈ H.endChart.source) :
    H.endChart x ∈ band (chordMid H c) (chordHalf H c) (5 / 8) 1 := by
  have hn := norm_chart_lt hs
  have h1 : 5 / 8 ≤ ‖H.endChart x‖ := not_lt.1 fun h' =>
    hx ⟨_, mem_ball_zero_iff.2 h', H.endChart.left_inv hs⟩
  refine ⟨⟨h1, hn.le⟩, ?_⟩
  rw [← h.mem_polygonSet_iff ⟨by linarith, hn⟩, H.endChart.left_inv hs]
  exact hK

omit [RiemannSurface Y] in
/-- The pushed band is in the chart. -/
theorem stretch_mem_target {z : ℂ}
    (hz : z ∈ band (chordMid H c) (chordHalf H c) (5 / 8) (3 / 4)) :
    stretch (chordMid H c) (chordHalf H c) z ∈ H.endChart.target := by
  obtain ⟨hh, hπ, -, -⟩ := chord_bounds (H := H) h.lt
  exact mem_endChart_target H ((norm_stretch_le hh hπ hz).trans_lt (by norm_num))

/-- The push is continuous and injective on the part of the polygon outside. -/
theorem pushIn_spec :
    ContinuousOn (pushIn H c) {x ∈ outerClosed H | ι x ∈ P.polygonSet f} ∧
      InjOn (pushIn H c) {x ∈ outerClosed H | ι x ∈ P.polygonSet f} := by
  obtain ⟨hh, hπ, -, -⟩ := chord_bounds (H := H) h.lt
  set D := {x ∈ outerClosed H | ι x ∈ P.polygonSet f}
  set B := band (chordMid H c) (chordHalf H c) (5 / 8) (3 / 4)
  have hB : ∀ x ∈ D, x ∈ H.endChart.source → ‖H.endChart x‖ ≤ 3 / 4 → H.endChart x ∈ B :=
    fun x hx hs hn => ⟨⟨(h.chart_mem_band hx.1 hx.2 hs).1.1, hn⟩, (h.chart_mem_band hx.1 hx.2 hs).2⟩
  have hin : ∀ x ∈ D, x ∈ H.endChart.source → ‖H.endChart x‖ ≤ 3 / 4 →
      pushIn H c x = H.endChart.symm (stretch (chordMid H c) (chordHalf H c) (H.endChart x)) :=
    fun x hx hs hn => if_pos ⟨hs, hB x hx hs hn⟩
  set S₁ := H.endChart.symm '' closedBall 0 (3 / 4)
  set S₂ := (H.endChart.symm '' ball 0 (3 / 4))ᶜ
  have hS₁ : IsClosed S₁ := ((isCompact_closedBall _ _).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono fun z hz => mem_endChart_target H
      ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)))).isClosed
  have hS₂ : IsClosed S₂ := (H.endChart.isOpen_image_symm_of_subset_target isOpen_ball fun z hz =>
    mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl
  have h₁ : ∀ x ∈ S₁, x ∈ H.endChart.source ∧ ‖H.endChart x‖ ≤ 3 / 4 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_endChart_target H ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))
    exact ⟨H.endChart.map_target hz',
      (H.endChart.right_inv hz').symm ▸ mem_closedBall_zero_iff.1 hz⟩
  have hfix : ∀ x ∈ S₂, pushIn H c x = x := fun x hx => pushIn_of_not hh fun hc =>
    hx ⟨_, mem_ball_zero_iff.2 hc.2, H.endChart.left_inv hc.1⟩
  constructor
  · intro x hx
    have hsplit : D ⊆ (D ∩ S₁) ∪ (D ∩ S₂) := fun y hy => by
      by_cases hy' : y ∈ H.endChart.symm '' ball 0 (3 / 4)
      exacts [.inl ⟨hy, image_mono ball_subset_closedBall hy'⟩, .inr ⟨hy, hy'⟩]
    refine ContinuousWithinAt.mono ?_ hsplit
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hx₁ : x ∈ S₁
      · refine ContinuousWithinAt.congr_of_mem ?_
          (fun y hy => hin y hy.1 (h₁ y hy.2).1 (h₁ y hy.2).2)
          ⟨hx, hx₁⟩
        have hst : ContinuousWithinAt
            (fun y => stretch (chordMid H c) (chordHalf H c) (H.endChart y)) (D ∩ S₁) x :=
          ContinuousWithinAt.comp (g := stretch (chordMid H c) (chordHalf H c)) (t := B)
            ((continuousOn_stretch hh hπ) _ (hB x hx (h₁ x hx₁).1 (h₁ x hx₁).2))
            (H.endChart.continuousAt (h₁ x hx₁).1).continuousWithinAt
            fun y hy => hB y hy.1 (h₁ y hy.2).1 (h₁ y hy.2).2
        exact ContinuousAt.comp_continuousWithinAt (g := H.endChart.symm)
          (H.endChart.continuousAt_symm (h.stretch_mem_target
            (hB x hx (h₁ x hx₁).1 (h₁ x hx₁).2))) hst
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          hx₁ (hS₁.closure_subset_iff.2 inter_subset_right hcl)
    · by_cases hx₂ : x ∈ S₂
      · exact continuousWithinAt_id.congr_of_mem (fun y hy => hfix y hy.2) ⟨hx, hx₂⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          hx₂ (hS₂.closure_subset_iff.2 inter_subset_right hcl)
  · have key : ∀ x ∈ D, ∀ y ∈ D, x ∈ S₁ → pushIn H c x = pushIn H c y → x = y := by
      intro x hx y hy hx₁ he
      obtain ⟨hxs, hxn⟩ := h₁ x hx₁
      rw [hin x hx hxs hxn] at he
      by_cases hy₁ : y ∈ S₁
      · obtain ⟨hys, hyn⟩ := h₁ y hy₁
        rw [hin y hy hys hyn] at he
        exact H.endChart.injOn hxs hys (injOn_stretch hh hπ (hB x hx hxs hxn) (hB y hy hys hyn)
          (H.endChart.symm.injOn (h.stretch_mem_target (hB x hx hxs hxn))
            (h.stretch_mem_target (hB y hy hys hyn)) he))
      · rw [hfix y fun h' => hy₁ (image_mono ball_subset_closedBall h')] at he
        exact absurd (he ▸ ⟨_, mem_closedBall_zero_iff.2
          (norm_stretch_le hh hπ (hB x hx hxs hxn)), rfl⟩) hy₁
    intro x hx y hy he
    by_cases hx₁ : x ∈ S₁
    · exact key x hx y hy hx₁ he
    by_cases hy₁ : y ∈ S₁
    · exact (key y hy x hx hy₁ he.symm).symm
    rwa [hfix x fun h' => hx₁ (image_mono ball_subset_closedBall h'),
      hfix y fun h' => hy₁ (image_mono ball_subset_closedBall h')] at he

/-- Points pushed from the chart stay in it; a point of an edge of the band, or of its inner side,
goes to the rays at the ends of the chord. -/
theorem pushIn_of_mem_source {x : H.Surface} (hx : x ∈ outerClosed H)
    (hK : ι x ∈ P.polygonSet f) (hs : x ∈ H.endChart.source) :
    pushIn H c x ∈ H.endChart.source ∧
      (|offset (chordMid H c) (H.endChart x)| = chordHalf H c ∨ ‖H.endChart x‖ = 5 / 8 →
        pushIn H c x ∈ H.alphaSet) := by
  obtain ⟨hh, hπ, -, -⟩ := chord_bounds (H := H) h.lt
  have hb := h.chart_mem_band hx hK hs
  unfold pushIn
  split_ifs with hc
  · refine ⟨H.endChart.map_target (h.stretch_mem_target hc.2), fun he => ?_⟩
    rcases stretch_edge hh hπ hc.2 he.symm with h0 | hedge
    · rw [h0, symm_zero]
      exact .inl (.inl rfl)
    · exact edge_mem_alphaSet ((norm_stretch_le hh hπ hc.2).trans_lt (by norm_num)) hedge
  · refine ⟨hs, fun he => ?_⟩
    rw [← H.endChart.left_inv hs]
    refine edge_mem_alphaSet (norm_chart_lt hs) (he.resolve_right fun h5 => hc ⟨hs, ⟨hb.1.1, ?_⟩,
      hb.2⟩)
    rw [h5]
    norm_num

/-- The pushed inside is the inside outside the disc with the open sector. -/
theorem image_pushIn_open :
    pushIn H c '' (outerOpen H ∩ ι.source ∩ ι ⁻¹' interior (P.polygonSet f)) =
      (outerOpen H ∩ ι.source ∩ ι ⁻¹' interior (P.polygonSet f)) \
          H.endChart.symm '' closedBall 0 (7 / 10) ∪
        H.endChart.symm '' openBand (chordMid H c) (chordHalf H c) 0 (3 / 4) := by
  obtain ⟨hh, hπ, -, -⟩ := chord_bounds (H := H) h.lt
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hc : x ∈ H.endChart.source ∧ ‖H.endChart x‖ < 3 / 4
    · have hb := h.chart_mem_band (outerOpen_subset H hx.1.1) (interior_subset hx.2) hc.1
      rw [pushIn, if_pos ⟨hc.1, ⟨hb.1.1, hc.2.le⟩, hb.2⟩]
      refine .inr (mem_image_of_mem _ ?_)
      refine (stretch_mem_openBand_iff hh hπ ⟨⟨hb.1.1, hc.2.le⟩, hb.2⟩).2
        ⟨⟨lt_of_le_of_ne hb.1.1 fun h' => hx.1.1
          ⟨_, mem_closedBall_zero_iff.2 h'.ge, H.endChart.left_inv hc.1⟩, hc.2⟩, ?_⟩
      rw [← h.mem_interior_iff ⟨by linarith [hb.1.1], norm_chart_lt hc.1⟩,
        H.endChart.left_inv hc.1]
      exact hx.2
    · rw [pushIn_of_not hh hc]
      refine .inl ⟨hx, ?_⟩
      rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz
      have hz' := mem_endChart_target H (hz.trans_lt (by norm_num : (7 / 10 : ℝ) < 1))
      refine hc ⟨H.endChart.map_target hz', ?_⟩
      rw [H.endChart.right_inv hz']
      linarith
  · have hsec : H.endChart.symm '' openBand (chordMid H c) (chordHalf H c) 0 (3 / 4) ⊆
        pushIn H c '' (outerOpen H ∩ ι.source ∩ ι ⁻¹' interior (P.polygonSet f)) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := exists_stretch_eq hh hπ hw.1.2.le hw.2.le
      have hz' := (stretch_mem_openBand_iff hh hπ hz).1 hw
      have hz1 : ‖z‖ < 1 := by linarith [hz'.1.2]
      have ho : H.endChart.symm z ∈ outerOpen H := by
        rintro ⟨y, hy, he⟩
        rw [mem_closedBall_zero_iff] at hy
        rw [H.endChart.symm.injOn (mem_endChart_target H (hy.trans_lt (by norm_num)))
          (mem_endChart_target H hz1) he] at hy
        linarith [hz'.1.1]
      refine ⟨H.endChart.symm z, ⟨⟨ho, h.piece.mem_source _
        (outerClosed_notMem H (outerOpen_subset H ho))⟩,
        h.mem_interior_of_lt ⟨by linarith [hz'.1.1], hz1⟩ hz'.2⟩, ?_⟩
      rw [pushIn, if_pos ⟨H.endChart.map_target (mem_endChart_target H hz1), by
        rwa [H.endChart.right_inv (mem_endChart_target H hz1)]⟩,
        H.endChart.right_inv (mem_endChart_target H hz1)]
    rintro x (⟨hx, hx7⟩ | hx)
    · by_cases hc : x ∈ H.endChart.source ∧ ‖H.endChart x‖ < 3 / 4
      · refine hsec ⟨_, ⟨⟨?_, hc.2⟩, ?_⟩, H.endChart.left_inv hc.1⟩
        · exact lt_of_le_of_ne (norm_nonneg _) fun h' => hx7
            ⟨_, mem_closedBall_zero_iff.2 (by rw [← h']; norm_num), H.endChart.left_inv hc.1⟩
        · have hb := h.chart_mem_band (outerOpen_subset H hx.1.1) (interior_subset hx.2) hc.1
          rw [← h.mem_interior_iff ⟨by linarith [hb.1.1], norm_chart_lt hc.1⟩,
            H.endChart.left_inv hc.1]
          exact hx.2
      · exact ⟨x, hx, pushIn_of_not hh hc⟩
    · exact hsec hx

/-- The value of the piece is one exactly on the pushed inside. -/
theorem value_eq_indicator (hd : P.IsPolygonDisc f d) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    pieceDomain H ι f a =
      (pushIn H c '' (outerOpen H ∩ ι.source ∩ ι ⁻¹' interior (P.polygonSet f))).indicator 1 a := by
  classical
  obtain ⟨hh, hπ, -, -⟩ := chord_bounds (H := H) h.lt
  rw [h.image_pushIn_open, indicator_apply]
  by_cases hc : a ∈ H.endChart.source ∧ ‖H.endChart a‖ < 3 / 4
  · obtain ⟨hs, hn⟩ := hc
    have hla : H.endChart.symm (H.endChart a) = a := H.endChart.left_inv hs
    have h0 : 0 < ‖H.endChart a‖ := norm_pos_iff.2 fun h' => ha (.inl (.inl (.inl (by
      rw [← hla, h', symm_zero]; rfl))))
    obtain ⟨v1, v0⟩ := h.value h0 (norm_chart_lt hs) (hla.symm ▸ fun h' => ha (.inl h'))
    rw [hla] at v1 v0
    by_cases hlt : |offset (chordMid H c) (H.endChart a)| < chordHalf H c
    · rw [v1.2 hlt, if_pos (.inr ⟨_, ⟨⟨h0, hn⟩, hlt⟩, hla⟩)]
      rfl
    · have hle : ¬ |offset (chordMid H c) (H.endChart a)| ≤ chordHalf H c := fun hle =>
        ha (.inl (hla ▸ edge_mem_alphaSet (norm_chart_lt hs) (le_antisymm hle (not_lt.1 hlt))))
      rw [v0.2 hle, if_neg]
      rintro (⟨hx, -⟩ | ⟨w, hw, he⟩)
      · have hb := h.chart_mem_band (outerOpen_subset H hx.1.1) (interior_subset hx.2) hs
        exact hle hb.2
      · rw [← he, H.endChart.right_inv (mem_endChart_target H (hw.1.2.trans (by norm_num)))] at hlt
        exact hlt hw.2
  · have hnb : ∀ ρ : ℝ, ρ ≤ 3 / 4 → a ∉ H.endChart.symm '' ball 0 ρ := by
      rintro ρ hρ ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw
      have hw' := mem_endChart_target H (show ‖w‖ < 1 by linarith)
      exact hc ⟨H.endChart.map_target hw', by rw [H.endChart.right_inv hw']; linarith⟩
    have hd2 := hnb (1 / 2) (by norm_num)
    rw [pieceDomain_of_notMem ha hd2]
    have hoff : ι a ∈ P.off := (CurvePair.mem_off_iff (P := P)).2 fun b hb => by
      cases b
      exacts [ha (.inl ((h.piece.mem_lower a hd2).1 hb)),
        ha (.inr ((h.piece.mem_upper a hd2).1 hb))]
    have ho : a ∈ outerOpen H := by
      rintro ⟨w, hw, he⟩
      exact hnb (3 / 4) le_rfl ⟨w, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)), he⟩
    have h7 : a ∉ H.endChart.symm '' closedBall 0 (7 / 10) := by
      rintro ⟨w, hw, he⟩
      exact hnb (3 / 4) le_rfl ⟨w, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)), he⟩
    rcases hd.zero_or_one _ hoff with h' | h'
    · rw [h', if_neg]
      rintro (⟨hx, -⟩ | ⟨w, hw, he⟩)
      · exact P.notMem_polygonSet h.const hoff (by rw [h']; norm_num) (interior_subset hx.2)
      · exact hnb (3 / 4) le_rfl ⟨w, mem_ball_zero_iff.2 hw.1.2, he⟩
    · rw [h', if_pos (.inl ⟨⟨⟨ho, h.piece.mem_source a hd2⟩,
        P.mem_interior_polygonSet h.const hoff h'⟩, h7⟩)]
      rfl

/-- **The disc.** -/
theorem exists_disc (hd : P.IsPolygonDisc f d) :
    ∃ (p : ℂ → H.Surface) (s t : ℝ), s < t ∧ t < s + 2 * π ∧
      ContinuousOn p (closedBall 0 1) ∧ InjOn p (closedBall 0 1) ∧ IsOpen (p '' ball 0 1) ∧
      (∀ a ∉ H.alphaSet ∪ H.betaSet, pieceDomain H ι f a = (p '' ball 0 1).indicator 1 a) ∧
      (∀ u ∈ Icc s t, ∃ x ∈ outerClosed H, ι x = d (circlePoint u) ∧
        (x ∉ H.endChart.source → p (circlePoint u) = x) ∧
        (x ∈ H.endChart.source → p (circlePoint u) ∈ H.endChart.source ∧
          p (circlePoint u) ∈ H.alphaSet)) ∧
      (∀ u ∈ Icc t (s + 2 * π), d (circlePoint u) ∉ ι '' outerOpen H ∧
        p (circlePoint u) ∈ H.endChart.source ∧ p (circlePoint u) ∈ H.alphaSet) ∧
      (∃ u ∈ Ioo t (s + 2 * π), p (circlePoint u) = H.puncture) ∧
      p '' ball 0 1 ∩ H.endChart.symm '' ball 0 (1 / 2) =
        (fun q : ℝ × ℝ => H.endChart.symm ((q.1 : ℂ) * circlePoint q.2)) ''
          Ioo 0 (1 / 2) ×ˢ Ioo (H.angle c.2) (H.angle c.1) ∧
      ∀ a ∉ H.endChart.source, a ∈ p '' closedBall 0 1 → ι a ∈ P.polygonSet f := by
  obtain ⟨hh, hπ, hlo, hhi⟩ := chord_bounds (H := H) h.lt
  obtain ⟨s, t, hst, hts, hL, hLU, hJ, hin, houter, hinner⟩ := h.exists_cut hd
  obtain ⟨G, hGc, hGi, hGb, hGcl, hGid, hGL, hGmid⟩ := exists_reparam hst hts hL hLU hJ
  set L := cutArc ι d
  set A := ι '' outerClosed H
  set D := {x ∈ outerClosed H | ι x ∈ P.polygonSet f}
  have hcell : Jordan.cell (arc s t ∪ L) ⊆ closedBall 0 1 ∩ d ⁻¹' A := by
    rintro z (hz | ⟨u, hu, rfl⟩ | hz)
    · have hcl : z ∈ closedBall (0 : ℂ) 1 := by
        by_contra hz'
        refine (Jordan.disjoint_inside_outside _).le_bot ⟨hz, ?_⟩
        refine Jordan.compl_closedBall_subset_outside ?_ hz'
        rintro _ (⟨u, -, rfl⟩ | hw)
        exacts [mem_closedBall_zero_iff.2 (norm_circlePoint u).le, hw.1]
      exact ⟨hcl, image_mono (outerOpen_subset H) (hin ▸ mem_image_of_mem d hz).2⟩
    · exact ⟨mem_closedBall_zero_iff.2 (norm_circlePoint u).le, houter u hu⟩
    · obtain ⟨hz1, w, hw, he⟩ := hz
      refine ⟨hz1, _, fun h' => ?_, he⟩
      have := (symm_mem_ball_iff H (by rw [hw]; norm_num) (by norm_num)).1 h'
      rw [hw] at this
      exact lt_irrefl _ this
  have hAsrc : ∀ q ∈ A, ι.symm q ∈ outerClosed H ∧ ι (ι.symm q) = q := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ι.left_inv (h.piece.mem_source x (outerClosed_notMem H hx))]
    exact ⟨hx, rfl⟩
  have hAt : A ⊆ ι.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact ι.map_source (h.piece.mem_source x (outerClosed_notMem H hx))
  set e : ℂ → H.Surface := fun z => ι.symm (d (G z))
  have he : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ D ∧ ι (e z) = d (G z) := fun z hz => by
    have hz' := hcell (hGcl ▸ mem_image_of_mem G hz)
    refine ⟨⟨(hAsrc _ hz'.2).1, ?_⟩, (hAsrc _ hz'.2).2⟩
    rw [(hAsrc _ hz'.2).2]
    exact hd.image_closedBall ▸ mem_image_of_mem d hz'.1
  obtain ⟨hpc, hpi⟩ := h.pushIn_spec
  have hec : ContinuousOn e (closedBall 0 1) :=
    ι.continuousOn_symm.comp (hd.continuousOn.comp hGc
      (fun z hz => (hcell (hGcl ▸ mem_image_of_mem G hz)).1))
      fun z hz => hAt (hcell (hGcl ▸ mem_image_of_mem G hz)).2
  have himg : (fun z => pushIn H c (e z)) '' ball 0 1 =
      pushIn H c '' (outerOpen H ∩ ι.source ∩ ι ⁻¹' interior (P.polygonSet f)) := by
    rw [← image_image (pushIn H c) e]
    congr 1
    have : e '' ball 0 1 = ι.symm '' (d '' (G '' ball 0 1)) := by
      simp only [e, image_image]
    rw [this, hGb, hin]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, ⟨hqI, x, hx, rfl⟩, rfl⟩
      rw [ι.left_inv (h.piece.mem_source x (outerClosed_notMem H (outerOpen_subset H hx)))]
      exact ⟨⟨hx, h.piece.mem_source x (outerClosed_notMem H (outerOpen_subset H hx))⟩, hqI⟩
    · rintro x ⟨⟨hx, hxs⟩, hxI⟩
      exact ⟨ι x, ⟨hxI, mem_image_of_mem ι hx⟩, ι.left_inv hxs⟩
  have hedge : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ H.endChart.source →
      (d (G z) ∉ interior (P.polygonSet f) ∨ G z ∈ L) →
      pushIn H c (e z) ∈ H.endChart.source ∧ pushIn H c (e z) ∈ H.alphaSet := fun z hz hs hor => by
    obtain ⟨⟨hx, hK⟩, hι⟩ := he z hz
    obtain ⟨h1, h2⟩ := h.pushIn_of_mem_source hx hK hs
    refine ⟨h1, h2 ?_⟩
    have hb := h.chart_mem_band hx hK hs
    rcases hor with hor | ⟨-, w, hw, hwe⟩
    · refine .inl (le_antisymm hb.2 (not_lt.1 fun hlt => hor ?_))
      rw [← hι, ← H.endChart.left_inv hs]
      exact h.mem_interior_of_lt ⟨by linarith [hb.1.1], norm_chart_lt hs⟩ hlt
    · have hw' := mem_endChart_target H (show ‖w‖ < 1 by rw [hw]; norm_num)
      have hws : H.endChart.symm w ∈ ι.source := h.piece.mem_source _ fun h' => by
        have := (symm_mem_ball_iff H (by rw [hw]; norm_num) (by norm_num)).1 h'
        rw [hw] at this
        norm_num at this
      have : e z = H.endChart.symm w := ι.injOn
        (h.piece.mem_source _ (outerClosed_notMem H hx)) hws (hι.trans hwe.symm)
      rw [this, H.endChart.right_inv hw']
      exact .inr hw
  refine ⟨fun z => pushIn H c (e z), s, t, hst, hts, hpc.comp hec fun z hz => (he z hz).1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw hzw
    have h1 := hpi (he z hz).1 (he w hw).1 hzw
    have h2 := congrArg ι h1
    rw [(he z hz).2, (he w hw).2] at h2
    exact hGi hz hw (hd.injOn (hcell (hGcl ▸ mem_image_of_mem G hz)).1
      (hcell (hGcl ▸ mem_image_of_mem G hw)).1 h2)
  · rw [himg, h.image_pushIn_open]
    refine IsOpen.union (IsOpen.sdiff ?_ (IsCompact.isClosed ?_))
      (H.endChart.isOpen_image_symm_of_subset_target (isOpen_openBand le_rfl hπ) fun z hz =>
        mem_endChart_target H (hz.1.2.trans (by norm_num)))
    · rw [inter_assoc]
      exact (isOpen_outerOpen H).inter (ι.isOpen_inter_preimage isOpen_interior)
    · exact (isCompact_closedBall _ _).image_of_continuousOn (H.endChart.continuousOn_symm.mono
        fun z hz => mem_endChart_target H
          ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)))
  · intro a ha
    rw [himg]
    exact h.value_eq_indicator hd ha
  · intro u hu
    have hz : circlePoint u ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (norm_circlePoint u).le
    obtain ⟨⟨hx, hK⟩, hι⟩ := he _ hz
    rw [hGid u hu] at hι
    refine ⟨_, hx, hι, fun hns => if_neg fun hc => hns hc.1, fun hs => hedge _ hz hs (.inl ?_)⟩
    rw [hGid u hu]
    exact (hd.mem_frontier (mem_sphere_zero_iff_norm.2 (norm_circlePoint u))).2
  · intro u hu
    have hz : circlePoint u ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (norm_circlePoint u).le
    refine ⟨hinner u hu, hedge _ hz ?_ (.inr (hGL u hu))⟩
    obtain ⟨-, w, hw, hwe⟩ := hGL u hu
    have hws : H.endChart.symm w ∈ ι.source := h.piece.mem_source _ fun h' => by
      have := (symm_mem_ball_iff H (by rw [hw]; norm_num) (by norm_num)).1 h'
      rw [hw] at this
      norm_num at this
    rw [ι.injOn (h.piece.mem_source _ (outerClosed_notMem H (he _ hz).1.1)) hws
      ((he _ hz).2.trans hwe.symm)]
    exact H.endChart.map_target (mem_endChart_target H (by rw [hw]; norm_num))
  · set w := polar (chordMid H c) (5 / 8, 0)
    have hwn : ‖w‖ = 5 / 8 := norm_polar (p := (5 / 8, 0)) (by norm_num)
    have hwo : offset (chordMid H c) w = 0 :=
      offset_polar (p := (5 / 8, 0)) (by norm_num) ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    have hwI : ι (H.endChart.symm w) ∈ interior (P.polygonSet f) :=
      h.mem_interior_of_lt (by rw [hwn]; norm_num) (by rw [hwo, abs_zero]; exact hh)
    obtain ⟨z, hz, hze⟩ := hd.image_closedBall.symm ▸ interior_subset hwI
    have hzL : z ∈ L := ⟨hz, w, hwn, hze.symm⟩
    obtain ⟨u, hu, hGu⟩ := hGmid z hzL (mem_ball_of_mem_interior hd hz (hze ▸ hwI))
    refine ⟨u, hu, ?_⟩
    have hcl : circlePoint u ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (norm_circlePoint u).le
    have hw' := mem_endChart_target H (show ‖w‖ < 1 by rw [hwn]; norm_num)
    have hws : H.endChart.symm w ∈ ι.source := h.piece.mem_source _ fun h' => by
      have := (symm_mem_ball_iff H (by rw [hwn]; norm_num) (by norm_num)).1 h'
      rw [hwn] at this
      norm_num at this
    have hew : e (circlePoint u) = H.endChart.symm w := ι.injOn
      (h.piece.mem_source _ (outerClosed_notMem H (he _ hcl).1.1)) hws
      (by rw [(he _ hcl).2, hGu, hze])
    show pushIn H c (e (circlePoint u)) = H.puncture
    rw [hew, pushIn, if_pos ⟨H.endChart.map_target hw', by
      rw [H.endChart.right_inv hw']
      exact ⟨by rw [hwn]; norm_num, by rw [hwo, abs_zero]; exact hh.le⟩⟩, H.endChart.right_inv hw',
      show stretch (chordMid H c) (chordHalf H c) w = 0 by
        simp [stretch, height, polar, hwo, hwn]
        norm_num, symm_zero]
  · rw [himg, h.image_pushIn_open]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hW, w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw
      rcases hW with ⟨-, hn⟩ | ⟨w', hw', he'⟩
      · exact absurd ⟨w, mem_closedBall_zero_iff.2 (hw.le.trans (by norm_num)), rfl⟩ hn
      · rw [H.endChart.symm.injOn (mem_endChart_target H (hw'.1.2.trans (by norm_num)))
          (mem_endChart_target H (hw.trans (by norm_num))) he'] at hw'
        obtain ⟨θ, hθ, hwθ⟩ := exists_turn_angle w
        refine ⟨(‖w‖, θ), ⟨⟨hw'.1.1, hw⟩, ?_⟩, congrArg _ hwθ.symm⟩
        have hlt := hw'.2
        rw [hwθ, abs_offset_lt_iff hw'.1.1 hθ hlo hhi] at hlt
        rwa [chord_lo, chord_hi] at hlt
    · rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hn : ‖(r : ℂ) * circlePoint θ‖ = r := by
        rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      have hθ' : θ ∈ Icc (-(2 * π)) 0 :=
        ⟨by linarith [(H.angle_spec.2 c.2).1, hθ.1], by linarith [(H.angle_spec.2 c.1).2, hθ.2]⟩
      refine ⟨.inr ⟨_, ⟨by rw [hn]; exact ⟨hr.1, by linarith [hr.2]⟩, ?_⟩, rfl⟩,
        _, mem_ball_zero_iff.2 (hn.trans_lt hr.2), rfl⟩
      refine (abs_offset_lt_iff hr.1 hθ' hlo hhi).2 ?_
      rwa [chord_lo, chord_hi]
  · rintro a ha ⟨z, hz, rfl⟩
    have : pushIn H c (e z) = e z := by
      by_contra hne
      refine ha ?_
      have hs : e z ∈ H.endChart.source := by
        by_contra hns
        exact hne (if_neg fun hc => hns hc.1)
      exact (h.pushIn_of_mem_source (he z hz).1.1 (he z hz).1.2 hs).1
    show ι (pushIn H c (e z)) ∈ P.polygonSet f
    rw [this]
    exact (he z hz).1.2

end ChordAt

end FloerTheory.BorderedPairing
