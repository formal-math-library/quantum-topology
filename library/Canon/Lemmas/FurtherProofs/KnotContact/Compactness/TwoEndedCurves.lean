/-
Curves without energy for a target with two ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets

/-!
# Curves without energy between two ends

A curve without energy for a target with two ends is constant, or it stays in the closure of one
end, where it is a curve without energy for the target of this end.

## Main results

* `KnotContact.Compactness.Target.IsTwoEnded.eq_or_mapsTo`.
* `KnotContact.Compactness.Target.isBoundedCurve_of_mapsTo_closure`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness.Target

variable {T T' T₀ T₁ : Target} {A A₀ A₁ : Set Phase} {L : Set Phase} {R : ℝ} {S D : Set ℂ}
  {u : ℂ → Phase}

/-- Targets that agree on an open set agree on its closure. -/
theorem area_eq_of_mem_closure (hT : ContDiffOn ℝ ∞ T.acs punctured)
    (hTw : ContDiffOn ℝ ∞ T.weight punctured) (hT' : ContDiffOn ℝ ∞ T'.acs punctured)
    (hTw' : ContDiffOn ℝ ∞ T'.weight punctured) (hA : IsOpen A)
    (h : EqOn T.acs T'.acs A ∧ EqOn T.weight T'.weight A) {x : Phase} (hx : x ∈ punctured)
    (hxA : x ∈ closure A) : T.acs x = T'.acs x ∧ ∀ v w, T.area x v w = T'.area x v w := by
  have hsub : A ∩ punctured ⊆ closure A ∩ punctured := inter_subset_inter_left _ subset_closure
  have hcl : closure A ∩ punctured ⊆ closure (A ∩ punctured) := isOpen_punctured.closure_inter
  have key {F : Type} [TopologicalSpace F] [T2Space F] {f g : Phase → F}
      (hf : ContinuousOn f punctured) (hg : ContinuousOn g punctured) (hfg : EqOn f g A) :
      f x = g x :=
    (hfg.mono inter_subset_left).of_subset_closure (hf.mono inter_subset_right)
      (hg.mono inter_subset_right) hsub hcl ⟨hxA, hx⟩
  have hd {T : Target} (h : ContDiffOn ℝ ∞ T.weight punctured) :
      ContinuousOn (fderiv ℝ T.weight) punctured :=
    h.continuousOn_fderiv_of_isOpen isOpen_punctured (by simp)
  refine ⟨key hT.continuousOn hT'.continuousOn h.1, fun v w => ?_⟩
  rw [area, area, key hTw.continuousOn hTw'.continuousOn h.2, key (hd hTw) (hd hTw')
    fun y hy => (h.2.eventuallyEq_of_mem (hA.mem_nhds hy)).fderiv_eq]

/-- A curve in the closure of an end is a curve for the target of this end. -/
theorem isBoundedCurve_of_mapsTo_closure (hT : ContDiffOn ℝ ∞ T.acs punctured)
    (hTw : ContDiffOn ℝ ∞ T.weight punctured) (hT' : ContDiffOn ℝ ∞ T'.acs punctured)
    (hTw' : ContDiffOn ℝ ∞ T'.weight punctured) (hA : IsOpen A)
    (h : EqOn T.acs T'.acs A ∧ EqOn T.weight T'.weight A) (hu : IsBoundedCurve T L R S D u)
    (huA : MapsTo u (D ∩ S) (closure A)) :
    IsBoundedCurve T' L R S D u ∧ ∀ z ∈ D ∩ S, T'.density S u z = T.density S u z := by
  have key (z : ℂ) (hz : z ∈ D ∩ S) :=
    area_eq_of_mem_closure hT hTw hT' hTw' hA h (hu.mapsTo hz) (huA hz)
  refine ⟨⟨{ hu.toIsCurve with holomorphic := fun z hz => ?_ }, hu.norm_le⟩,
    fun z hz => ((key z hz).2 _ _).symm⟩
  rw [← (key z hz).1]
  exact hu.holomorphic z hz

/-- **A curve without energy for a target with two ends** is constant or stays in the closure of one
end. -/
theorem IsTwoEnded.eq_or_mapsTo (hT : T.IsTwoEnded T₀ T₁ A₀ A₁) (hS' : Convex ℝ S)
    (hc : IsPreconnected (D ∩ S)) (hu : IsBoundedCurve T L R S D u)
    (h0 : ∀ z ∈ D ∩ S, T.density S u z = 0) :
    (∃ y, ∀ z ∈ D ∩ S, u z = y) ∨ MapsTo u (D ∩ S) (closure A₀) ∨
      MapsTo u (D ∩ S) (closure A₁) := by
  have hcont : ContinuousOn u (D ∩ S) := hu.contDiffOn.continuousOn
  -- between the ends the differential vanishes
  have hd (z : ℂ) (hz : z ∈ D ∩ S) (hz₀ : u z ∉ closure A₀) (hz₁ : u z ∉ closure A₁) :
      fderivWithin ℝ u S z = 0 := by
    have hp := hu.mapsTo hz
    have h1 : T.acs (u z) (fderivWithin ℝ u S z 1) = fderivWithin ℝ u S z Complex.I := by
      rw [eq_neg_of_add_eq_zero_left (hu.holomorphic z hz), map_neg, hT.apply_apply _ hp, neg_neg]
    have h2 : fderivWithin ℝ u S z 1 = 0 := by
      by_contra hne
      have h3 := hT.area_pos _ hp hz₀ hz₁ _ hne
      rw [h1] at h3
      exact h3.ne' (h0 z hz)
    rw [h2, map_zero] at h1
    ext v : 1
    have h3 : fderivWithin ℝ u S z v =
        v.re • fderivWithin ℝ u S z 1 + v.im • fderivWithin ℝ u S z Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (by simp [Complex.re_add_im])
    rw [h3, h2, ← h1, smul_zero, smul_zero, add_zero]
    rfl
  have hclosed (A : Set Phase) {x : ℂ} (hx : x ∈ D ∩ S) (hxA : u x ∉ closure A) :
      ∀ᶠ y in 𝓝[D ∩ S] x, u y ∉ closure A :=
    (hcont x hx).eventually (isClosed_closure.isOpen_compl.mem_nhds hxA)
  by_cases hex : ∃ z₀ ∈ D ∩ S, u z₀ ∉ closure A₀ ∧ u z₀ ∉ closure A₁
  · obtain ⟨z₀, hz₀, h₀, h₁⟩ := hex
    refine .inl ⟨u z₀, fun z hz => (hc.induction₂ (fun x y => u x = u z₀ ↔ u y = u z₀)
      (fun x hx => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hz₀ hz).1 rfl⟩
    by_cases h : u x = u z₀
    · rw [← h] at h₀ h₁
      obtain ⟨ε, hε, hball⟩ :=
        Metric.mem_nhdsWithin_iff.1 ((hclosed A₀ hx h₀).and (hclosed A₁ hx h₁))
      obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hu.isOpen x hx.1
      set B := Metric.ball x (min ε δ)
      have hB : B ∩ S ⊆ D ∩ S := inter_subset_inter_left _
        ((Metric.ball_subset_ball (min_le_right ε δ)).trans hδD)
      have hB' {y : ℂ} (hy : y ∈ B ∩ S) : u y = u x := by
        refine ((convex_ball x _).inter hS').is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          ((hu.contDiffOn.differentiableOn (by simp)).mono hB) (fun w hw => ?_) hy
          ⟨Metric.mem_ball_self (lt_min hε hδ), hx.2⟩
        have h2 := hball ⟨Metric.ball_subset_ball (min_le_left ε δ) hw.1, hB hw⟩
        rw [inter_comm, fderivWithin_inter (Metric.isOpen_ball.mem_nhds hw.1)]
        exact hd w (hB hw) h2.1 h2.2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds x (lt_min hε hδ))] with y hy hyB
      rw [hB' ⟨hyB, hy.2⟩]
    · filter_upwards [(hcont x hx).eventually_ne h] with y hy
      exact iff_of_false h hy
  · push Not at hex
    right
    have hP {x y : ℂ} (hx : x ∈ D ∩ S) (hy : y ∈ D ∩ S) : u x ∈ closure A₀ ↔ u y ∈ closure A₀ := by
      refine hc.induction₂ (fun x y => u x ∈ closure A₀ ↔ u y ∈ closure A₀) (fun x hx => ?_)
        (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
      by_cases h : u x ∈ closure A₀
      · filter_upwards [self_mem_nhdsWithin, hclosed A₁ hx (hT.disjoint _ (hu.mapsTo hx) h)]
          with y hy hy'
        exact iff_of_true h (by_contra fun h' => hy' (hex y hy h'))
      · filter_upwards [hclosed A₀ hx h] with y hy
        exact iff_of_false h hy
    by_cases h : ∃ x ∈ D ∩ S, u x ∈ closure A₀
    · obtain ⟨x, hx, h⟩ := h
      exact .inl fun y hy => (hP hx hy).1 h
    · push Not at h
      exact .inr fun y hy => hex y hy (h y hy)

end KnotContact.Compactness.Target
