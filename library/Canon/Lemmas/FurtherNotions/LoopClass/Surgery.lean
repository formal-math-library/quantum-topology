/-
The resolutions of a closed curve of the plane at a double point, with their winding numbers.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.Parts
import Canon.Lemmas.FurtherNotions.LoopClass.Winding

/-!
# Surgery at a double point

At a double point a generic closed curve of the plane that runs `w` times around the origin is
resolved into two closed curves, which run `m` and `w - m` times around the origin, and into one
closed curve, which runs `w - 2 m` times around it.

* `FurtherNotions.LoopClass.IsGenericLoop.exists_surgery`
-/

open Set Topology MarkedSurface Complex
open scoped Real

namespace FurtherNotions.LoopClass

/-- The quotient of two points of a small disc is not a negative real number. -/
theorem div_mem_slitPlane_of_mem_ball {p x y : ℂ} (hx : x ∈ Metric.ball p (‖p‖ / 3))
    (hy : y ∈ Metric.ball p (‖p‖ / 3)) : y / x ∈ slitPlane := by
  rw [mem_ball_iff_norm] at hx hy
  have h1 : ‖p‖ - ‖x - p‖ ≤ ‖x‖ := by
    have := norm_sub_norm_le p (p - x)
    rw [sub_sub_cancel, norm_sub_rev p x] at this
    exact this
  have h2 : ‖y - x‖ ≤ ‖y - p‖ + ‖x - p‖ := by
    have := norm_sub_le (y - p) (x - p)
    rwa [sub_sub_sub_cancel_right] at this
  have h0 : 0 < ‖p‖ := by linarith [norm_nonneg (x - p)]
  have hx0 : 0 < ‖x‖ := by linarith
  have h3 : y / x = 1 + (y - x) / x := by
    rw [sub_div, div_self (norm_pos_iff.1 hx0)]
    ring
  rw [h3]
  refine mem_slitPlane_of_norm_lt_one ?_
  rw [norm_div, div_lt_one hx0]
  linarith

/-- Rounding off a corner in a small chart moves no point across the negative real axis. -/
theorem bend_div_mem_slitPlane {e : OpenPartialHomeomorph ℂ ℂ} {p x : ℂ} {ε₁ ε₂ : ℝ}
    (hsq : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target) (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1)
    (hp : e.source ⊆ Metric.ball p (‖p‖ / 3)) (hx : x ≠ 0) : bend e ε₁ ε₂ x / x ∈ slitPlane := by
  by_cases h : x ∈ closedSquare e
  · exact div_mem_slitPlane_of_mem_ball (hp h.1) (hp (apply_bend hsq h₁ h₂ h).1.1)
  · rw [bend_of_notMem h, div_self hx]
    exact one_mem_slitPlane

variable {c : ℝ → ℂ} {T : ℝ} {w : ℤ}

/-- **Surgery at a double point.** A generic closed curve `c` in an open set `R`, which runs `w`
times around the origin, is resolved at a double point into two closed curves `α`, `β` that meet
transversally, and into a closed curve `γ`, all of them generic. -/
theorem IsGenericLoop.exists_surgery (h : IsGenericLoop c T) (hw : HasWinding c T w) {R : Set ℂ}
    (hR : IsOpen R) (hcR : ∀ u, c u ∈ R) {s t : ℝ} (hst : s < t) (htT : t < s + T)
    (hc : c s = c t) : ∃ (α β γ : ℝ → ℂ) (m : ℤ),
      (IsGenericLoop α (t - s) ∧ HasWinding α (t - s) m ∧ ∀ u, α u ∈ R) ∧
      (IsGenericLoop β (s + T - t) ∧ HasWinding β (s + T - t) (w - m) ∧ ∀ u, β u ∈ R) ∧
      (IsGenericLoop γ T ∧ HasWinding γ T (w - 2 * m) ∧ ∀ u, γ u ∈ R) ∧
      Transverse Rᶜ (range α) (range β) ∧
      IsResolution Rᶜ (range c) (c s) (range α ∪ range β) (range γ) := by
  obtain ⟨F, hF, hFc, hFT⟩ := hw
  have hc0 : ∀ u, c u ≠ 0 := fun u => hFc u ▸ exp_ne_zero _
  obtain ⟨e, η, he, heW⟩ := h.exists_isCornerChart hst htT hc (hR.inter Metric.isOpen_ball)
    ⟨hcR s, Metric.mem_ball_self (div_pos (norm_pos_iff.2 (hc0 s)) three_pos)⟩
  have heR : e.source ⊆ R := heW.trans inter_subset_left
  have heb := heW.trans inter_subset_right
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (show exp (F t) = exp (F s) by rw [hFc, hFc, hc])
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have hbR : ∀ {ε₁ ε₂ : ℝ} {x : ℂ}, |ε₁| = 1 → |ε₂| = 1 → x ∈ R → bend e ε₁ ε₂ x ∈ R := by
    intro ε₁ ε₂ x h₁ h₂ hx
    by_cases hxQ : x ∈ closedSquare e
    · exact heR (apply_bend he.square h₁ h₂ hxQ).1.1
    · rwa [bend_of_notMem hxQ]
  have hα := h.subloop he (he.isPart h)
  have hβ := h.subloop he (he.isPart' h)
  have hγ := h.reversed he
  have hη := he.pos
  have hl := he.lt_left
  have hr := he.lt_right
  refine ⟨_, _, _, m, ⟨hα, ?_, fun u => hbR abs_one abs_one (hcR _)⟩,
    ⟨hβ, ?_, fun u => hbR h1' h1' (hcR _)⟩, ⟨hγ, ?_, fun u => ?_⟩,
    he.transverse h fun u hu => hu (hcR u),
    he.isResolution h (disjoint_compl_right_iff_subset.2 heR)⟩
  · have h1 := hasWinding_wrap (w := m) hF (he.isPart h).pos (a := s) (by rw [add_sub_cancel, hm])
    simp only [hFc] at h1
    exact h1.of_div_mem_slitPlane hα.continuous hα.periodic fun u =>
      bend_div_mem_slitPlane he.square abs_one abs_one heb (hc0 _)
  · have h1 := hasWinding_wrap (w := w - m) hF (he.isPart' h).pos (a := t) (by
      rw [add_sub_cancel, hm, hFT]
      push_cast
      ring)
    simp only [hFc] at h1
    exact h1.of_div_mem_slitPlane hβ.continuous hβ.periodic fun u =>
      bend_div_mem_slitPlane he.square h1' h1' heb (hc0 _)
  · have h1 := hasWinding_reversal (m := m) hF (a := (s + t - T) / 2) h.pos hFT hm (by linarith)
      hst (by linarith)
    simp only [hFc] at h1
    refine h1.of_div_mem_slitPlane hγ.continuous hγ.periodic fun u =>
      bend_div_mem_slitPlane he.square (abs_reversalSign _ _ _)
        ((abs_neg _).trans (abs_reversalSign _ _ _)) heb ?_
    unfold reversal
    split_ifs
    exacts [hc0 _, hc0 _]
  · refine hbR (abs_reversalSign _ _ _) ((abs_neg _).trans (abs_reversalSign _ _ _)) ?_
    unfold reversal
    split_ifs
    exacts [hcR _, hcR _]

end FurtherNotions.LoopClass
