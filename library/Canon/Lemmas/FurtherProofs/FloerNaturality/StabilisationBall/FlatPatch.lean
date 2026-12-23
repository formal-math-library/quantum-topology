/-
A function with the signs of the third coordinate outside a ball, made equal to it further out.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.CapFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Making a function the third coordinate outside a ball

A smooth function without critical zeros which has the signs of the third coordinate outside the unit
ball has the signs of one which equals the third coordinate outside the ball of radius two.

## Main results

* `FurtherProofs.StabilisationBall.exists_isFlatOutside`.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {f : Space → ℝ}

/-- At a zero outside the ball the function increases with the third coordinate. -/
theorem fderiv_single_pos (hf : ContDiff ℝ ∞ f) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (hout : ∀ x : Space, 1 ≤ ‖x‖ → (0 < f x ↔ 0 < x 2) ∧ (f x = 0 ↔ x 2 = 0)) {x : Space}
    (hx : 1 < ‖x‖) (h0 : x 2 = 0) : 0 < fderiv ℝ f x (EuclideanSpace.single 2 1) := by
  have hfx : f x = 0 := (hout x hx.le).2.2 h0
  have hline : ∀ v : Space, HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hf.differentiable (by simp) x).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hnear : ∀ v : Space, ∀ᶠ t : ℝ in 𝓝 0, 1 < ‖x + t • v‖ := fun v => by
    have hc : Continuous fun t : ℝ => ‖x + t • v‖ := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hx))
  -- along the plane the function vanishes
  have hplane : ∀ v : Space, v 2 = 0 → fderiv ℝ f x v = 0 := fun v hv => by
    refine (hline v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hnear v] with t ht
    exact (hout _ ht.le).2.2 (by simp [h0, hv])
  refine lt_of_le_of_ne ?_ fun h => hreg x hfx (ContinuousLinearMap.ext fun v => ?_)
  · have hs := (hline (EuclideanSpace.single 2 1)).tendsto_slope_zero_right
    refine ge_of_tendsto hs ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hnear (EuclideanSpace.single 2 1))]
      with t (ht : 0 < t) htn
    have h2 : 0 < f (x + t • EuclideanSpace.single 2 1) := (hout _ htn.le).1.2 (by simp [h0, ht])
    simp only [zero_add, zero_smul, add_zero, hfx, sub_zero, smul_eq_mul]
    positivity
  · have h2 : v = (v - v 2 • EuclideanSpace.single 2 1) + v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      simp
    rw [h2, map_add, map_smul, ← h, hplane _ (by simp)]
    simp

/-- A function with the signs of the third coordinate outside the unit ball has the signs of one which
is the third coordinate outside a larger ball. -/
theorem exists_isFlatOutside (hf : ContDiff ℝ ∞ f) (hreg : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (hout : ∀ x : Space, 1 ≤ ‖x‖ → (0 < f x ↔ 0 < x 2) ∧ (f x = 0 ↔ x 2 = 0)) :
    ∃ κ : Space → ℝ, IsFlatOutside κ 2 ∧ ∀ x, (0 < κ x ↔ 0 < f x) ∧ (κ x = 0 ↔ f x = 0) := by
  let χ : ContDiffBump (0 : Space) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have h2c : ContDiff ℝ ∞ fun x : Space => x 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  let κ : Space → ℝ := fun x => χ x * f x + (1 - χ x) * x 2
  have hin : ∀ x : Space, ‖x‖ < 3 / 2 → κ =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    simp [κ, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hs : ∀ x, (0 < κ x ↔ 0 < f x) ∧ (κ x = 0 ↔ f x = 0) := fun x => by
    rcases lt_or_ge ‖x‖ (3 / 2) with hx | hx
    · rw [(hin x hx).eq_of_nhds]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨h1, h2⟩ := hout x (by linarith)
      have h3 := χ.nonneg (x := x)
      have h4 := χ.le_one (x := x)
      have h5 : χ x = 0 ∨ 0 < χ x := h3.eq_or_lt.imp Eq.symm id
      simp only [κ]
      rcases lt_trichotomy (f x) 0 with h | h | h
      · have hx2 : x 2 < 0 := lt_of_le_of_ne (not_lt.1 fun h' => (h1.2 h').not_gt h)
          fun h' => h.ne (h2.2 h')
        have : χ x * f x + (1 - χ x) * x 2 < 0 := by
          rcases h5 with h5 | h5
          · rw [h5]; linarith
          · nlinarith
        exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_false this.ne h.ne⟩
      · rw [h, h2.1 h]
        simp
      · have hx2 : 0 < x 2 := h1.1 h
        have : 0 < χ x * f x + (1 - χ x) * x 2 := by
          rcases h5 with h5 | h5
          · rw [h5]; linarith
          · nlinarith
        exact ⟨iff_of_true this h, iff_of_false this.ne' h.ne'⟩
  refine ⟨κ, ⟨two_pos, (hχ.mul hf).add ((contDiff_const.sub hχ).mul h2c), fun x hx => ?_,
    fun x hx => ?_⟩, hs⟩
  · have hfx : f x = 0 := (hs x).2.1 hx
    rcases lt_or_ge ‖x‖ (3 / 2) with hlt | hge
    · rw [(hin x hlt).fderiv_eq]
      exact hreg x hfx
    · have hx0 : x 2 = 0 := (hout x (by linarith)).2.1 hfx
      have hd1 : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
      have hd2 : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
      have hd3 : HasFDerivAt (fun x : Space => x 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      have hκ : HasFDerivAt κ _ x := (hd1.hasFDerivAt.mul hd2.hasFDerivAt).add
        ((hd1.hasFDerivAt.const_sub 1).mul hd3)
      have hd : fderiv ℝ κ x (EuclideanSpace.single 2 1) =
          χ x * fderiv ℝ f x (EuclideanSpace.single 2 1) + (1 - χ x) := by
        rw [hκ.fderiv, hfx, hx0]
        simp
      have hp := fderiv_single_pos hf hreg hout (by linarith) hx0
      intro h0
      rw [h0, zero_apply] at hd
      have h4 := χ.nonneg (x := x)
      have h5 := χ.le_one (x := x)
      rcases h4.eq_or_lt with h6 | h6
      · rw [← h6] at hd; norm_num at hd
      · nlinarith [mul_pos h6 hp]
  · have h1 : χ x = 0 := χ.zero_of_le_dist (by simpa using hx)
    simp [κ, h1]

end FurtherProofs.StabilisationBall

end
