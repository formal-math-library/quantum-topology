/-
Functions which vanish on a half of a plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Growth away from a plane

Let a function with nonzero differential vanish on a half of a plane. Then its absolute value is
about a multiple of the distance from the plane: where it grows, the distance decreases at most by a
factor close to one.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_mul_pos_of_half_plane`.
* `FurtherProofs.KuperbergFramed.exists_growth_of_half_plane`.
-/

open Set Metric Filter Topology

namespace FurtherProofs.KuperbergFramed

private theorem norm_add_smul_single_le (w : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : ‖w + ((t - 1) * w 0) • EuclideanSpace.single 0 (1 : ℝ)‖ ≤ ‖w‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have h2 : w 0 + (t - 1) * w 0 = t * w 0 := by ring
  simp [h2]
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0 h1)

private theorem add_smul_single_mem_ball {a x : EuclideanSpace ℝ (Fin 3)} {ε t : ℝ} (h0 : a 0 = 0)
    (hx : x ∈ ball a ε) (ht : t ∈ Icc (0 : ℝ) 1) :
    x + ((t - 1) * x 0) • EuclideanSpace.single 0 (1 : ℝ) ∈ ball a ε := by
  rw [mem_ball, dist_eq_norm] at hx ⊢
  refine lt_of_le_of_lt ?_ hx
  have h2 := norm_add_smul_single_le (x - a) ht.1 ht.2
  rwa [PiLp.sub_apply, h0, sub_zero, sub_add_eq_add_sub] at h2

private theorem hasDerivAt_add_smul_single {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hg : DifferentiableAt ℝ g (x + ((t - 1) * x 0) • EuclideanSpace.single 0 (1 : ℝ))) :
    HasDerivAt (fun t : ℝ => g (x + ((t - 1) * x 0) • EuclideanSpace.single 0 (1 : ℝ)))
      (x 0 * fderiv ℝ g (x + ((t - 1) * x 0) • EuclideanSpace.single 0 (1 : ℝ))
        (EuclideanSpace.single 0 1)) t := by
  have h2 : HasDerivAt (fun t : ℝ => x + ((t - 1) * x 0) • EuclideanSpace.single 0 (1 : ℝ))
      (x 0 • EuclideanSpace.single 0 (1 : ℝ)) t :=
    ((((hasDerivAt_id t).sub_const 1).mul_const (x 0)).smul_const _).const_add x |>.congr_deriv
      (by rw [one_mul])
  have h3 := hg.hasFDerivAt.comp_hasDerivAt t h2
  rwa [map_smul, smul_eq_mul] at h3

/-- A function which vanishes on a half of a plane changes there in the direction across it only. -/
theorem fderiv_eq_of_half_plane {g : EuclideanSpace ℝ (Fin 3) → ℝ} {a : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g a) (h0 : a 0 = 0) (h1 : a 1 = 0)
    (hg0 : ∀ᶠ x in 𝓝 a, x 0 = 0 → 0 < x 1 → g x = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g a v = v 0 * fderiv ℝ g a (EuclideanSpace.single 0 1) := by
  have key : ∀ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 → 0 < w 1 → fderiv ℝ g a w = 0 := by
    intro w hw0 hw1
    have h2 : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
    have h3 : HasDerivAt (fun t : ℝ => g (a + t • w)) (fderiv ℝ g a w) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := g) (f := fun t : ℝ => a + t • w)
        (by simpa using hg.hasFDerivAt) h2
    have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (a + t • w) = 0 := by
      have h5 : Tendsto (fun t : ℝ => a + t • w) (𝓝[>] 0) (𝓝 a) := by
        simpa using h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [h5.eventually hg0, self_mem_nhdsWithin] with t ht (htp : 0 < t)
      exact ht (by simp [h0, hw0]) (by simpa [h1] using mul_pos htp hw1)
    have h5 : g (a + (0 : ℝ) • w) = 0 :=
      tendsto_nhds_unique (h3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (h4.mono fun t ht => ht.symm))
    refine (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h3.hasDerivWithinAt ?_
    exact (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : ℝ)).congr_of_eventuallyEq h4 h5
  have e1 := key (EuclideanSpace.single 1 1) (by simp) (by simp)
  have e2 := key (EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1) (by simp) (by simp)
  rw [map_add, e1, zero_add] at e2
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, e1, e2]
  simp

/-- **A function which vanishes on a half of a plane** has opposite signs on the two sides of this
half. -/
theorem eventually_mul_pos_of_half_plane {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : EuclideanSpace ℝ (Fin 3)} (hg : ContDiffAt ℝ 1 g a) (hd : fderiv ℝ g a ≠ 0)
    (h0 : a 0 = 0) (h1 : a 1 = 0) (hg0 : ∀ᶠ x in 𝓝 a, x 0 = 0 → 0 < x 1 → g x = 0) :
    ∀ᶠ x in 𝓝 a, x 0 ≠ 0 → 0 < x 1 →
      0 < fderiv ℝ g a (EuclideanSpace.single 0 1) * (x 0 * g x) := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hD := fderiv_eq_of_half_plane (hg.differentiableAt (by simp)) h0 h1 hg0
  set D := fderiv ℝ g a e
  have hD0 : D ≠ 0 := fun h => hd (ContinuousLinearMap.ext fun v => by simp [hD v, h])
  have hpos : ∀ᶠ x in 𝓝 a, 0 < D * fderiv ℝ g x e :=
    ((((hg.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).const_mul D).eventually
      (lt_mem_nhds (mul_self_pos.2 hD0)))
  have hdiff : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hdiff.and (hpos.and hg0))
  filter_upwards [ball_mem_nhds a hε] with x hx hx0 hx1
  -- the segment across the plane
  let m : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => x + ((t - 1) * x 0) • e
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, m t ∈ ball a ε := fun t ht => add_smul_single_mem_ball h0 hx ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => g (m t)) (x 0 * fderiv ℝ g (m t) e) t :=
    fun t ht => hasDerivAt_add_smul_single (hball (hm t ht)).1
  obtain ⟨c, hc, hcx⟩ := exists_hasDerivAt_eq_slope (fun t => g (m t)) _ zero_lt_one
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    fun t ht => hder t (Ioo_subset_Icc_self ht)
  have hm0 : g (m 0) = 0 :=
    (hball (hm 0 (left_mem_Icc.2 zero_le_one))).2.2 (by simp [m, e]) (by simpa [m, e])
  have hm1 : m 1 = x := by simp [m]
  rw [hm0, hm1, sub_zero, sub_zero, div_one] at hcx
  rw [← hcx, show D * (x 0 * (x 0 * fderiv ℝ g (m c) e)) = x 0 ^ 2 * (D * fderiv ℝ g (m c) e) by
    ring]
  exact mul_pos (by positivity) (hball (hm c (Ioo_subset_Icc_self hc))).2.1

/-- **Growth away from a plane.** Let a function with nonzero differential vanish on a half of a
plane. Where its absolute value grows, the distance from the plane decreases at most by a factor
close to one. -/
theorem exists_growth_of_half_plane {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {a : EuclideanSpace ℝ (Fin 3)} (hg : ContDiffAt ℝ 2 g a) (hd : fderiv ℝ g a ≠ 0)
    (h0 : a 0 = 0) (h1 : a 1 = 0) (hg0 : ∀ᶠ x in 𝓝 a, x 0 = 0 → 0 < x 1 → g x = 0) :
    ∃ C ≥ 0, ∃ W ∈ 𝓝 a, ∀ q ∈ W, ∀ z ∈ W, 0 < q 1 → 0 < z 1 → |g q| ≤ |g z| →
      |q 0| * (1 - C * ‖z - q‖) ≤ |z 0| := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hD := fderiv_eq_of_half_plane (hg.differentiableAt (by simp)) h0 h1 hg0
  set D := fderiv ℝ g a e
  have hD0 : 0 < |D| := abs_pos.2 fun h => hd (ContinuousLinearMap.ext fun v => by simp [hD v, h])
  have hg' : ContDiffAt ℝ 1 (fderiv ℝ g) a := hg.fderiv_right (by norm_num)
  obtain ⟨L, T, hT, hL⟩ := hg'.exists_lipschitzOnWith
  have hdiff : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have hnear : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ g x - fderiv ℝ g a‖ ≤ |D| / 2 :=
    (hg'.continuousAt.eventually (closedBall_mem_nhds _ (half_pos hD0))).mono fun x hx =>
      mem_closedBall_iff_norm.1 hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hT (hdiff.and (hnear.and hg0)))
  -- the line through a point across the plane
  let m : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t =>
    x + ((t - 1) * x 0) • e
  have hm : ∀ x ∈ ball a ε, ∀ t ∈ Icc (0 : ℝ) 1, m x t ∈ ball a ε := fun x hx t ht =>
    add_smul_single_mem_ball h0 hx ht
  have hm1 : ∀ x, m x 1 = x := fun x => by simp [m]
  have hm0 : ∀ x ∈ ball a ε, 0 < x 1 → g (m x 0) = 0 := fun x hx hx1 =>
    (hball (hm x hx 0 (left_mem_Icc.2 zero_le_one))).2.2.2 (by simp [m, e]) (by simpa [m, e])
  have hder : ∀ x ∈ ball a ε, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => g (m x t)) (x 0 * fderiv ℝ g (m x t) e) t := fun x hx t ht =>
    hasDerivAt_add_smul_single (hball (hm x hx t ht)).2.1
  -- the value is comparable with the distance from the plane
  have hval : ∀ x ∈ ball a ε, 0 < x 1 → |D| / 2 * |x 0| ≤ |g x| := fun x hx hx1 => by
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t => g (m x t) - t * (x 0 * D))
      (f' := fun t => x 0 * fderiv ℝ g (m x t) e - 1 * (x 0 * D)) (C := |x 0| * (|D| / 2))
      (fun t ht => ((hder x hx t ht).sub ((hasDerivAt_id t).mul_const _)).hasDerivWithinAt)
      fun t ht => ?_
    · simp only [hm1, hm0 x hx hx1, one_mul, zero_mul, sub_zero, Real.norm_eq_abs] at h2
      have h3 := abs_sub_abs_le_abs_sub (x 0 * D) (g x)
      rw [abs_sub_comm, abs_mul] at h3
      linarith
    · rw [one_mul, ← mul_sub, norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h3 := ((fderiv ℝ g (m x t) - fderiv ℝ g a).le_opNorm e).trans_eq (by rw [he, mul_one])
      exact h3.trans (hball (hm x hx t (Ico_subset_Icc_self ht))).2.2.1
  refine ⟨2 * L / |D|, by positivity, ball a ε, ball_mem_nhds a hε, fun q hq z hz hq1 hz1 hqz => ?_⟩
  -- the quotients of the values by the distances are close to each other
  have hquot : |g q * z 0 - g z * q 0| ≤ |q 0| * |z 0| * (L * ‖z - q‖) := by
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t => g (m q t) * z 0 - g (m z t) * q 0)
      (f' := fun t => q 0 * fderiv ℝ g (m q t) e * z 0 - z 0 * fderiv ℝ g (m z t) e * q 0)
      (C := |q 0| * |z 0| * (L * ‖z - q‖))
      (fun t ht => (((hder q hq t ht).mul_const _).sub
        ((hder z hz t ht).mul_const _)).hasDerivWithinAt) fun t ht => ?_
    · simpa only [hm1, hm0 q hq hq1, hm0 z hz hz1, zero_mul, sub_zero, Real.norm_eq_abs] using h2
    · have ht' := Ico_subset_Icc_self ht
      have h3 : q 0 * fderiv ℝ g (m q t) e * z 0 - z 0 * fderiv ℝ g (m z t) e * q 0 =
          q 0 * z 0 * (fderiv ℝ g (m q t) - fderiv ℝ g (m z t)) e := by
        rw [sub_apply]
        ring
      rw [h3, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine ((fderiv ℝ g (m q t) - fderiv ℝ g (m z t)).le_opNorm e).trans ?_
      rw [he, mul_one, ← dist_eq_norm, dist_comm]
      refine (hL.dist_le_mul _ (hball (hm z hz t ht')).1 _ (hball (hm q hq t ht')).1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ L.2
      rw [dist_eq_norm]
      have h4 := norm_add_smul_single_le (z - q) ht'.1 ht'.2
      rwa [show m z t - m q t = z - q + ((t - 1) * (z - q) 0) • e by
        simp only [m, PiLp.sub_apply, mul_sub, sub_smul]; abel]
  rcases le_or_gt |q 0| |z 0| with hle | hlt
  · refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) hle
    have : 0 ≤ 2 * L / |D| * ‖z - q‖ := by positivity
    linarith
  · have hz0 : 0 < |z 0| := by
      refine abs_pos.2 fun h => ?_
      have h2 := (hval q hq hq1).trans hqz
      rw [(hball hz).2.2.2 h hz1, abs_zero] at h2
      nlinarith [abs_nonneg (z 0)]
    have h2 := abs_sub_abs_le_abs_sub (g z * q 0) (g q * z 0)
    rw [abs_sub_comm, abs_mul, abs_mul] at h2
    have h3 : |D| / 2 * |z 0| * (|q 0| - |z 0|) ≤ |g z| * (|q 0| - |z 0|) :=
      mul_le_mul_of_nonneg_right (hval z hz hz1) (by linarith)
    have h4 : |z 0| * (|D| / 2 * (|q 0| - |z 0|)) ≤ |z 0| * (|q 0| * (L * ‖z - q‖)) := by
      nlinarith [mul_le_mul_of_nonneg_right hqz (abs_nonneg (z 0))]
    have h5 := le_of_mul_le_mul_left h4 hz0
    have h6 : |q 0| - |z 0| ≤ |q 0| * (2 * L / |D| * ‖z - q‖) := by
      rw [← mul_le_mul_iff_right₀ (half_pos hD0)]
      refine h5.trans_eq ?_
      field_simp
    linarith

end FurtherProofs.KuperbergFramed
