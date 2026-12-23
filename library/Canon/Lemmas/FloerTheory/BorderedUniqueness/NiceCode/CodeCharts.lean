/-
The crossings of the bordered code and their charts.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.OuterDarts

/-!
# The charts of the code

The crossings of the code are those of the α- and β-curves and the puncture.  Their charts are
the frames of the auxiliary pair, scaled so that they miss the disc bounded by the rim, and the
chart at the puncture in which the loops are the axes.

## Main definitions

* `FloerTheory.BorderedUniqueness.NiceCode.codePoint`: the crossings of the code.
* `FloerTheory.BorderedUniqueness.NiceCode.codeChart`: their charts.
* `FloerTheory.BorderedUniqueness.NiceCode.codeCorner`: the corners in these charts.
* `FloerTheory.BorderedUniqueness.NiceCode.besideDart`: the two corners beside a dart.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

/-- The corner on the side `v` of a dart: its own on the left, the one before on the right. -/
def besideDart {α : Type*} (c : α × ZMod 4) (v : Bool) : α × ZMod 4 :=
  (c.1, if v then c.2 else c.2 - 1)

/-- The point of a crossing of the code. -/
def codePoint (H : AnalyticBorderedDiagram torusCircle) :
    Option ↥(H.alphaSet ∩ H.betaSet) → H.Surface
  | some x => x
  | none => H.puncture

theorem codePoint_injective (H : AnalyticBorderedDiagram torusCircle) :
    Function.Injective (codePoint H) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · have e : H.puncture = (y : H.Surface) := h
    exact absurd (e ▸ y.2.2) (notMem_betaSet_of_mem_source H H.endChart_spec.1)
  · have e : (x : H.Surface) = H.puncture := h
    exact absurd (e ▸ x.2.2) (notMem_betaSet_of_mem_source H H.endChart_spec.1)
  · exact congrArg some (Subtype.ext h)

theorem mem_range_codePoint (H : AnalyticBorderedDiagram torusCircle) {y : H.Surface} :
    y ∈ range (codePoint H) ↔ y = H.puncture ∨ y ∈ H.alphaSet ∩ H.betaSet := by
  constructor
  · rintro ⟨_ | x, rfl⟩
    exacts [Or.inl rfl, Or.inr x.2]
  · rintro (rfl | h)
    exacts [⟨none, rfl⟩, ⟨some ⟨y, h⟩, rfl⟩]

variable {H : AnalyticBorderedDiagram torusCircle} {d : ℕ} {P : CurvePair H.Surface d}
  (hP : IsAuxPair H P)

include hP

/-- Off the small disc a point off the pair is off the curves of the diagram. -/
theorem notMem_curves_of_mem_off {x : H.Surface} (hd : x ∉ disc H (1 / 4)) (hx : x ∈ P.off) :
    x ∉ H.alphaSet ∪ H.betaSet := by
  obtain ⟨h0, h1⟩ := Bool.forall_bool.1 (P.mem_off_iff.1 hx)
  rintro (h | h)
  · exact h0 ((hP.union_false_iff x hd).2 h)
  · exact h1 (hP.union_true ▸ Or.inl h)

/-- Off the disc of the rim the two pairs of curves agree. -/
theorem mem_off_iff_of_notMem_disc {x : H.Surface} (hd : x ∉ disc H (3 / 4)) :
    x ∈ P.off ↔ x ∉ H.alphaSet ∪ H.betaSet := by
  have hd' : x ∉ disc H (1 / 4) := fun h => hd (disc_mono H (by norm_num) h)
  refine ⟨notMem_curves_of_mem_off hP hd', fun h => ?_⟩
  rw [P.mem_off_iff, Bool.forall_bool, hP.union_false_iff x hd', hP.union_true]
  exact ⟨fun ha => h (Or.inl ha), fun hb => hb.elim (fun hb => h (Or.inr hb))
    fun hr => hd (rim_subset_disc H hr)⟩

/-- The frame at a β-crossing, scaled to miss the disc of the rim. -/
theorem exists_scaledChart (x : ↥(H.alphaSet ∩ H.betaSet)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ χ : OpenPartialHomeomorph H.Surface ℂ, IsPositive χ ∧
      χ.target = ball 0 1 ∧ χ.source ⊆ (disc H (3 / 4))ᶜ ∧
      ∀ w ∈ ball (0 : ℂ) 1, (ρ : ℂ) * w ∈ (P.frame (betaCrossing hP x)).chart.target ∧
        χ.symm w = (P.frame (betaCrossing hP x)).chart.symm ((ρ : ℂ) * w) := by
  refine (P.frame (betaCrossing hP x)).isPositive.exists_unit
    (by rw [(P.frame (betaCrossing hP x)).target_eq]; exact mem_ball_self one_pos) ?_ one_pos
  rw [(P.frame (betaCrossing hP x)).symm_zero]
  exact (isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds
    (notMem_disc_of_mem_betaSet H (by norm_num) x.2.2)

/-- The chart of a crossing of the code. -/
def codeChart : Option ↥(H.alphaSet ∩ H.betaSet) → OpenPartialHomeomorph H.Surface ℂ
  | some x => (exists_scaledChart hP x).choose_spec.2.2.choose
  | none => punctureChart H

/-- The scale of the chart at a β-crossing. -/
def codeScale (x : ↥(H.alphaSet ∩ H.betaSet)) : ℝ := (exists_scaledChart hP x).choose

theorem codeScale_spec (x : ↥(H.alphaSet ∩ H.betaSet)) :
    0 < codeScale hP x ∧ codeScale hP x ≤ 1 :=
  ⟨(exists_scaledChart hP x).choose_spec.1, (exists_scaledChart hP x).choose_spec.2.1⟩

theorem codeChart_some_symm (x : ↥(H.alphaSet ∩ H.betaSet)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (codeChart hP (some x)).symm w =
      (P.frame (betaCrossing hP x)).chart.symm ((codeScale hP x : ℂ) * w) :=
  ((exists_scaledChart hP x).choose_spec.2.2.choose_spec.2.2.2 w hw).2

theorem codeChart_target (p : Option ↥(H.alphaSet ∩ H.betaSet)) :
    (codeChart hP p).target = ball 0 1 := by
  obtain _ | x := p
  exacts [punctureChart_target H, (exists_scaledChart hP x).choose_spec.2.2.choose_spec.2.1]

theorem codeChart_symm_zero (p : Option ↥(H.alphaSet ∩ H.betaSet)) :
    (codeChart hP p).symm 0 = codePoint H p := by
  obtain _ | x := p
  · exact punctureChart_symm_zero H
  · rw [codeChart_some_symm hP x (mem_ball_self one_pos), mul_zero,
      (P.frame (betaCrossing hP x)).symm_zero]
    rfl

/-- The chart at a β-crossing misses the disc of the rim. -/
theorem codeChart_some_notMem_disc (x : ↥(H.alphaSet ∩ H.betaSet)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : (codeChart hP (some x)).symm w ∉ disc H (3 / 4) :=
  (exists_scaledChart hP x).choose_spec.2.2.choose_spec.2.2.1
    ((codeChart hP (some x)).map_target ((codeChart_target hP (some x)).symm ▸ hw))

/-- In the chart at a β-crossing the two families of curves are the axes. -/
theorem codeChart_some_axes (x : ↥(H.alphaSet ∩ H.betaSet)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((codeChart hP (some x)).symm w ∈ H.alphaSet ↔ w.im = 0) ∧
      ((codeChart hP (some x)).symm w ∈ H.betaSet ↔ w.re = 0) := by
  have hd := codeChart_some_notMem_disc hP x hw
  have hρ := (codeScale_spec hP x).1
  have ht := ((exists_scaledChart hP x).choose_spec.2.2.choose_spec.2.2.2 w hw).1
  obtain ⟨h1, h2⟩ := (P.frame (betaCrossing hP x)).mem_union_iff _
    ((P.frame (betaCrossing hP x)).target_eq.subset ht)
  rw [← hP.union_false_iff _ fun h => hd (disc_mono H (by norm_num) h)]
  rw [codeChart_some_symm hP x hw] at hd ⊢
  refine ⟨h1.trans ?_, ?_⟩
  · show ((codeScale hP x : ℂ) * w).im = 0 ↔ _
    simp [hρ.ne']
  · refine ⟨fun hb => ?_, fun h => ?_⟩
    · have h3 : ((codeScale hP x : ℂ) * w).re = 0 := h2.1 (hP.union_true ▸ Or.inl hb)
      simpa [hρ.ne'] using h3
    · rcases (hP.union_true ▸ h2.2 (show ((codeScale hP x : ℂ) * w).re = 0 by simp [h]) :
        _ ∈ H.betaSet ∪ rim H) with h' | h'
      exacts [h', absurd (rim_subset_disc H h') hd]

theorem isPositive_codeChart_some (x : ↥(H.alphaSet ∩ H.betaSet)) :
    IsPositive (codeChart hP (some x)) :=
  (exists_scaledChart hP x).choose_spec.2.2.choose_spec.1

/-- The chart at a β-crossing is a crossing chart of the diagram. -/
theorem isCrossingChart_codeChart (x : ↥(H.alphaSet ∩ H.betaSet)) :
    Manifold3.IsCrossingChart univ H.alphaSet H.betaSet (x : H.Surface)
      (CornerChart.onUniv (codeChart hP (some x))) := by
  set χ := codeChart hP (some x)
  have h0 : (0 : ℂ) ∈ χ.target := (codeChart_target hP _).symm ▸ mem_ball_self one_pos
  refine CornerChart.isCrossingChart_onUniv (codeChart_target hP _) ?_ ?_ fun y hy => ?_
  · exact (codeChart_symm_zero hP (some x)).subst (motive := fun y => y ∈ χ.source)
      (χ.map_target h0)
  · rw [show (x : H.Surface) = χ.symm 0 from (codeChart_symm_zero hP (some x)).symm,
      χ.right_inv h0]
  · have h := codeChart_some_axes hP x (codeChart_target hP (some x) ▸ χ.map_source hy)
    rwa [χ.left_inv hy] at h

/-- A corner of the code. -/
def codeCorner (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) : Set H.Surface :=
  (codeChart hP c.1).symm '' sector c.2

theorem cornerSet_onUniv (p : Option ↥(H.alphaSet ∩ H.betaSet)) (j : ZMod 4) :
    cornerSet (CornerChart.onUniv (codeChart hP p)) j = codeCorner hP (p, j) := rfl

/-- A corner of the code misses the curves. -/
theorem codeCorner_subset (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    codeCorner hP c ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
  obtain ⟨_ | x, j⟩ := c
  · exact fun y hy => (punctureCorner_subset H j hy).2
  · rintro _ ⟨w, hw, rfl⟩ h
    have h' := codeChart_some_axes hP x (Manifold3.sector_subset_ball j hw)
    rcases h with h | h
    · exact Manifold3.im_ne_zero_of_mem_sector hw (h'.1.1 h)
    · exact Manifold3.re_ne_zero_of_mem_sector hw (h'.2.1 h)

theorem isPreconnected_codeCorner (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    IsPreconnected (codeCorner hP c) :=
  (Manifold3.convex_sector _).isPreconnected.image _ ((codeChart hP c.1).continuousOn_symm.mono
    ((Manifold3.sector_subset_ball _).trans (codeChart_target hP c.1).ge))

/-- The corners of a β-crossing agree near it. -/
theorem eventually_mem_codeCorner (x : ↥(H.alphaSet ∩ H.betaSet)) (j : ZMod 4) {γ : ℝ → H.Surface}
    (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (x : H.Surface)))
    (hq : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ P.quarter ((betaCrossing hP x, j) : P.Dart)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ codeCorner hP (some x, j) := by
  set χ := codeChart hP (some x)
  obtain ⟨hρ, hρ1⟩ := codeScale_spec hP x
  have hx : (x : H.Surface) = χ.symm 0 := (codeChart_symm_zero hP (some x)).symm
  have hsrc : (x : H.Surface) ∈ χ.source :=
    hx ▸ χ.map_target ((codeChart_target hP (some x)).symm ▸ mem_ball_self one_pos)
  filter_upwards [hγ.eventually (χ.open_source.mem_nhds hsrc), hq] with s hs ⟨z, hz, he⟩
  set w := χ (γ s)
  have hw : w ∈ ball (0 : ℂ) 1 := codeChart_target hP (some x) ▸ χ.map_source hs
  have he' := (χ.left_inv hs).symm.trans (codeChart_some_symm hP x hw)
  have ht := ((exists_scaledChart hP x).choose_spec.2.2.choose_spec.2.2.2 w hw).1
  have hzt : z ∈ (P.frame (betaCrossing hP x)).chart.target :=
    (P.frame _).target_eq.symm ▸ Manifold3.sector_subset_ball _ hz
  obtain rfl : (codeScale hP x : ℂ) * w = z :=
    ((P.frame _).chart.symm.injOn hzt ht (he.trans he')).symm
  obtain ⟨-, h1, h2⟩ := mem_sector_iff_dir.1 hz
  rw [mul_left_comm, Complex.re_ofReal_mul] at h1
  rw [mul_left_comm, Complex.im_ofReal_mul] at h2
  exact ⟨w, mem_sector_iff_dir.2 ⟨hw, pos_of_mul_pos_right h1 hρ.le,
    pos_of_mul_pos_right h2 hρ.le⟩, χ.left_inv hs⟩

/-- The charts of the code induce one orientation. -/
theorem joinedDiscs_codeChart (p : Option ↥(H.alphaSet ∩ H.betaSet)) :
    LSP.JoinedDiscs (codeChart hP p).symm (LSP.smallDisc (codePoint H p)) := by
  obtain _ | x := p
  · exact joinedDiscs_punctureChart H
  · have h := LSP.joinedDiscs_round_smallDisc (isPositive_codeChart_some hP x) one_pos (a := 0)
      (by rw [codeChart_target])
    rw [show LSP.round (codeChart hP (some x)) 0 1 = (codeChart hP (some x)).symm from
      funext fun z => by simp [LSP.round], codeChart_symm_zero] at h
    exact h

theorem areCoherentlyOriented_codeChart [PreconnectedSpace H.Surface] {m : ℕ}
    (e : Fin m → Option ↥(H.alphaSet ∩ H.betaSet)) :
    AreCoherentlyOriented fun p => CornerChart.onUniv (codeChart hP (e p)) := fun p q => by
  obtain ⟨h, hc, hi, he⟩ := (joinedDiscs_codeChart hP (e p)).trans
    ((LSP.joinedDiscs_smallDisc _ _).trans (joinedDiscs_codeChart hP (e q)).symm)
  exact ⟨h, hc, fun t ht => ⟨hi t ht, fun _ _ => mem_univ _⟩, fun z hz => he z hz⟩

end FloerTheory.BorderedUniqueness.NiceCode
