/-
Superharmonic functions near a corner.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.CauchyIntegral
import Canon.Lemmas.FurtherProofs.BorderedCells.Covector

/-!
# Superharmonic functions near a corner

The curl of the differential of a function, composed with a complex structure, is minus the
Laplacian for that structure.  So a function of one variable that is bent enough makes of any smooth
function without critical point, divided by a small number, one that is superharmonic near a point
where it is positive, for all structures of a compact family at once.  The sign of a curl does not
change under holomorphic maps.

## Main definitions

* `FurtherProofs.BorderedCells.bend`: the function of one variable.
* `FurtherProofs.BorderedCells.curl`: the curl of a field of covectors.

## Main results

* `FurtherProofs.BorderedCells.curl_pullback`: the curl under holomorphic maps.
* `FurtherProofs.BorderedCells.exists_curl_bend_nonneg`: the superharmonic function.
-/

open Set Filter Metric Topology
open BorderedFloer.CurveBootstrap (area)

noncomputable section

namespace FurtherProofs.BorderedCells

/-- Powers of the positive part are differentiable. -/
theorem hasDerivAt_max_pow (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ (n + 2)) ((n + 2) * max s 0 ^ (n + 1)) s := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun s => (n + 2) * max s 0 ^ (n + 1))
    (fun s hs => ?_) ?_ ?_ s
  · rcases lt_or_gt_of_ne hs with h | h
    · simp only [max_eq_right h.le, zero_pow (Nat.succ_ne_zero n), mul_zero]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun r hr => by simp [max_eq_right hr.le])
    · simp only [max_eq_left h.le]
      refine ((hasDerivAt_pow (n + 2) s).congr_of_eventuallyEq
        ((eventually_gt_nhds h).mono fun r hr => by simp [max_eq_left hr.le])).congr_deriv ?_
      simp
  · exact ((continuous_id.max continuous_const).pow _).continuousAt
  · exact (continuous_const.mul ((continuous_id.max continuous_const).pow _)).continuousAt

/-- The function `1 - (1 - t)³` up to one, continued by one. -/
def bend (t : ℝ) : ℝ :=
  1 - max (1 - t) 0 ^ 3

/-- Its derivative. -/
def bendDeriv (t : ℝ) : ℝ :=
  3 * max (1 - t) 0 ^ 2

/-- The derivative is as stated. -/
theorem hasDerivAt_bend (t : ℝ) : HasDerivAt bend (bendDeriv t) t := by
  have h := (hasDerivAt_max_pow 1 (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  refine (h.const_sub 1).congr_deriv ?_
  simp only [bendDeriv]
  push_cast
  ring

/-- The second derivative. -/
theorem hasDerivAt_bendDeriv (t : ℝ) : HasDerivAt bendDeriv (-(6 * max (1 - t) 0)) t := by
  have h := (hasDerivAt_max_pow 0 (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  refine (h.const_mul 3).congr_deriv ?_
  push_cast
  ring

/-- The bent function is twice continuously differentiable. -/
theorem contDiff_bend : ContDiff ℝ 2 bend := by
  have h1 : deriv bend = bendDeriv := funext fun t => (hasDerivAt_bend t).deriv
  have h2 : deriv bendDeriv = fun t => -(6 * max (1 - t) 0) :=
    funext fun t => (hasDerivAt_bendDeriv t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_bend t).differentiableAt, by simp, ?_⟩
  rw [h1, contDiff_one_iff_deriv, h2]
  exact ⟨fun t => (hasDerivAt_bendDeriv t).differentiableAt,
    (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).neg⟩

/-- The values are at most one. -/
theorem bend_le_one (t : ℝ) : bend t ≤ 1 :=
  sub_le_self _ (pow_nonneg (le_max_right _ _) 3)

/-- Beyond one the values are one. -/
theorem bend_eq_one {t : ℝ} (ht : 1 ≤ t) : bend t = 1 := by
  simp [bend, max_eq_right (sub_nonpos.2 ht)]

/-- The values are at least the number, up to one. -/
theorem min_le_bend {t : ℝ} (ht : 0 ≤ t) : min t 1 ≤ bend t := by
  rcases le_or_gt t 1 with h | h
  · rw [min_eq_left h, bend, max_eq_left (sub_nonneg.2 h)]
    nlinarith [mul_nonneg ht (sub_nonneg.2 h), mul_nonneg (mul_nonneg ht (sub_nonneg.2 h)) ht]
  · rw [min_eq_right h.le, bend_eq_one h.le]

/-- The values are at most three times the number. -/
theorem bend_le_mul {t : ℝ} (ht : 0 ≤ t) : bend t ≤ 3 * t := by
  rcases le_or_gt t 1 with h | h
  · rw [bend, max_eq_left (sub_nonneg.2 h)]
    nlinarith [mul_nonneg ht (sub_nonneg.2 h), mul_nonneg (mul_nonneg ht (sub_nonneg.2 h)) ht,
      sq_nonneg t, mul_nonneg (sq_nonneg t) ht]
  · rw [bend_eq_one h.le]
    linarith

/-- The curl of a field of covectors. -/
def curl (η : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ η z 1 Complex.I - fderiv ℝ η z Complex.I 1

/-- The curl of a multiple. -/
theorem curl_smul {φ : ℂ → ℝ} {η : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hη : DifferentiableAt ℝ η z) :
    curl (fun y => φ y • η y) z = wedge (fderiv ℝ φ z) (η z) + φ z * curl η z := by
  rw [curl, fderiv_fun_smul hφ hη]
  simp only [curl, wedge, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- **Holomorphic maps** multiply the curl by the square of the modulus of the derivative. -/
theorem curl_pullback {h : ℂ → ℂ} {η : ℂ → ℂ →L[ℝ] ℝ} {O : Set ℂ} {z : ℂ} (hO : IsOpen O)
    (hz : z ∈ O) (hh : DifferentiableOn ℂ h O) (hη : DifferentiableAt ℝ η (h z)) :
    curl (fun y => (η (h y)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv h y))) z =
      ‖deriv h z‖ ^ 2 * curl η (h z) := by
  have h1 : HasFDerivAt h ((ContinuousLinearMap.mul ℝ ℂ) (deriv h z)) z := by
    refine ((hh.differentiableAt (hO.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have h2 : HasFDerivAt (deriv h) ((ContinuousLinearMap.mul ℝ ℂ) (deriv (deriv h) z)) z := by
    refine (((hh.deriv hO).differentiableAt (hO.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have h3 := (hη.hasFDerivAt.comp z h1).clm_comp
    ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z h2)
  rw [curl, show fderiv ℝ (fun y => (η (h y)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv h y))) z = _
    from h3.fderiv]
  set B := fderiv ℝ η (h z)
  set c := deriv h z
  have hB : ∀ v w : ℂ, B v w = v.re * (w.re * B 1 1 + w.im * B 1 Complex.I) +
      v.im * (w.re * B Complex.I 1 + w.im * B Complex.I Complex.I) := fun v w => by
    rw [apply_eq_re_im B v, add_apply, smul_apply, smul_apply, apply_eq_re_im (B 1) w,
      apply_eq_re_im (B Complex.I) w]
    simp only [smul_eq_mul]
  simp only [Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    mul_one]
  rw [hB c, hB (c * Complex.I), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, curl]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, add_zero]
  ring

/-- **A superharmonic function near a point.**  Let complex structures that keep the orientation
depend smoothly on a number in the unit interval and a point, and let a smooth function have no
critical point at `c`.  Then, divided by a small number and bent, it is superharmonic for all the
structures where it is not negative near `c`. -/
theorem exists_curl_bend_nonneg {A : ℝ × ℂ → ℂ →L[ℝ] ℂ} {L : ℂ → ℝ} {U : Set ℂ} {c : ℂ}
    (hU : IsOpen U) (hc : c ∈ U) (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) 1 ×ˢ U))
    (hA2 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ U, ∀ v, A (r, z) (A (r, z) v) = -v ∧ 0 ≤ area v (A (r, z) v))
    (hL : ContDiffOn ℝ 2 L U) (hLc : fderiv ℝ L c ≠ 0) :
    ∃ ρ > 0, ball c ρ ⊆ U ∧ ∃ ℓ₀ > 0, ∀ ℓ ∈ Ioc 0 ℓ₀, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball c ρ, 0 ≤ L z →
      0 ≤ curl (fun y => (fderiv ℝ (fun y => bend (L y / ℓ)) y).comp (A (r, y))) z := by
  have hdL : ContDiffOn ℝ 1 (fderiv ℝ L) U := hL.fderiv_of_isOpen hU (by norm_num)
  have hω : ContDiffOn ℝ 1 (fun q : ℝ × ℂ => (fderiv ℝ L q.2).comp (A q)) (Icc (0 : ℝ) 1 ×ˢ U) :=
    (hdL.comp contDiffOn_snd fun q hq => hq.2).clm_comp hA
  -- near the point the structures are bounded and the composed differential is Lipschitz
  obtain ⟨ρ, M, K, hρ, hρU, hMK⟩ : ∃ ρ M K : ℝ, 0 < ρ ∧ ball c ρ ⊆ U ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      ∀ z ∈ ball c ρ, ‖A (r, z)‖ ≤ M ∧ |curl (fun y => (fderiv ℝ L y).comp (A (r, y))) z| ≤ K := by
    obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := Metric.isOpen_iff.1 hU c hc
    suffices h : ∃ ρ M K : ℝ, 0 < ρ ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball c ρ ∩ U, ‖A (r, z)‖ ≤ M ∧
        |curl (fun y => (fderiv ℝ L y).comp (A (r, y))) z| ≤ K by
      obtain ⟨ρ, M, K, hρ, h⟩ := h
      exact ⟨min ρ₀ ρ, M, K, lt_min hρ₀ hρ, (ball_subset_ball (min_le_left _ _)).trans hρ₀U,
        fun r hr z hz => h r hr z ⟨ball_subset_ball (min_le_right _ _) hz,
          hρ₀U (ball_subset_ball (min_le_left _ _) hz)⟩⟩
    refine isCompact_Icc.induction_on (p := fun S => ∃ ρ M K : ℝ, 0 < ρ ∧ ∀ r ∈ S,
      ∀ z ∈ ball c ρ ∩ U, ‖A (r, z)‖ ≤ M ∧
        |curl (fun y => (fderiv ℝ L y).comp (A (r, y))) z| ≤ K) ⟨1, 0, 0, one_pos, by simp⟩
      (fun S T hST ⟨ρ, M, K, hρ, h⟩ => ⟨ρ, M, K, hρ, fun r hr => h r (hST hr)⟩)
      (fun S T ⟨ρ, M, K, hρ, h⟩ ⟨ρ', M', K', hρ', h'⟩ => ⟨min ρ ρ', max M M', max K K',
        lt_min hρ hρ', fun r hr z hz => ?_⟩) fun r₀ hr₀ => ?_
    · rcases hr with hr | hr
      · obtain ⟨h1, h2⟩ := h r hr z ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
        exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩
      · obtain ⟨h1, h2⟩ := h' r hr z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
        exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩
    have hmem : (r₀, c) ∈ Icc (0 : ℝ) 1 ×ˢ ball c ρ₀ := ⟨hr₀, mem_ball_self hρ₀⟩
    have hsub : Icc (0 : ℝ) 1 ×ˢ ball c ρ₀ ⊆ Icc (0 : ℝ) 1 ×ˢ U := prod_mono_right hρ₀U
    obtain ⟨K, t, ht, hK⟩ := ((hω.mono hsub) _ hmem).exists_lipschitzOnWith
      ((convex_Icc _ _).prod (convex_ball _ _))
    have hb : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ ball c ρ₀] (r₀, c), ‖A q‖ < ‖A (r₀, c)‖ + 1 :=
      ((hA.mono hsub).continuousOn _ hmem).norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 (nhdsWithin_prod_eq r₀ c _ _ ▸ inter_mem ht hb)
    rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds c hρ₀)] at hT
    obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1 hT
    refine ⟨S, hS, ρ, ‖A (r₀, c)‖ + 1, 2 * K, hρ, fun r hr z hz => ⟨?_, ?_⟩⟩
    · exact (show ‖A (r, z)‖ < _ from (hST (mk_mem_prod hr (hρT hz.1))).2).le
    · set η := fun y => (fderiv ℝ L y).comp (A (r, y))
      have hl : LipschitzOnWith K η (ball c ρ) := fun y hy y' hy' => by
        refine (hK (hST (mk_mem_prod hr (hρT hy))).1 (hST (mk_mem_prod hr (hρT hy'))).1).trans ?_
        simp [Prod.edist_eq]
      have hn : ‖fderiv ℝ η z‖ ≤ K := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz.1) hl
      have hv : ∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 → |fderiv ℝ η z v w| ≤ K := fun v w hv hw => by
        have h1 := ((fderiv ℝ η z v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
          ((fderiv ℝ η z).le_opNorm v) (norm_nonneg w))
        rw [hv, hw, mul_one, mul_one] at h1
        exact h1.trans hn
      calc |curl η z| ≤ |fderiv ℝ η z 1 Complex.I| + |fderiv ℝ η z Complex.I 1| := abs_sub _ _
        _ ≤ K + K := add_le_add (hv _ _ (by simp) (by simp)) (hv _ _ (by simp) (by simp))
        _ = 2 * K := by ring
  -- the differential is bounded below
  set m := ‖fderiv ℝ L c‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.2 hLc)
  obtain ⟨ρ', hρ', hm'⟩ := Metric.eventually_nhds_iff_ball.1
    ((hdL.continuousOn.continuousAt (hU.mem_nhds hc)).norm.eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hLc))))
  set M' := max M 1
  have hM' : 0 < M' := one_pos.trans_le (le_max_right _ _)
  have hK1 : 0 < |K| + 1 := by positivity
  refine ⟨min ρ ρ', lt_min hρ hρ', (ball_subset_ball (min_le_left _ _)).trans hρU,
    m ^ 2 / (2 * M' * (|K| + 1)), by positivity, fun ℓ hℓ r hr z hz hLz => ?_⟩
  have hzρ := ball_subset_ball (min_le_left ρ ρ') hz
  have hzU := hρU hzρ
  obtain ⟨hAz, hKz⟩ := hMK r hr z hzρ
  have hmz : m ≤ ‖fderiv ℝ L z‖ := (hm' z (ball_subset_ball (min_le_right _ _) hz)).le
  set η := fun y => (fderiv ℝ L y).comp (A (r, y))
  have hLd : ∀ y ∈ U, HasFDerivAt (fun y => L y / ℓ) (ℓ⁻¹ • fderiv ℝ L y) y := fun y hy => by
    simpa [div_eq_inv_mul] using (((hL.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hy)).hasFDerivAt).const_mul ℓ⁻¹
  have hev : (fun y => (fderiv ℝ (fun y => bend (L y / ℓ)) y).comp (A (r, y))) =ᶠ[𝓝 z]
      fun y => (bendDeriv (L y / ℓ) * ℓ⁻¹) • η y := by
    filter_upwards [hU.mem_nhds hzU] with y hy
    have h := (hasDerivAt_bend (L y / ℓ)).comp_hasFDerivAt y (hLd y hy)
    rw [show fderiv ℝ (fun y => bend (L y / ℓ)) y = _ from h.fderiv, smul_smul,
      ContinuousLinearMap.smul_comp]
  have h := ((hasDerivAt_bendDeriv (L z / ℓ)).comp_hasFDerivAt z (hLd z hzU)).mul_const ℓ⁻¹
  have hφ : HasFDerivAt (fun y => bendDeriv (L y / ℓ) * ℓ⁻¹)
      (ℓ⁻¹ • (-(6 * max (1 - L z / ℓ) 0) • (ℓ⁻¹ • fderiv ℝ L z))) z := h
  have hηd : DifferentiableAt ℝ η z :=
    (((hω.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hr, hy⟩ :
      ContDiffOn ℝ 1 η U).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hzU))
  have hcurl : curl (fun y => (fderiv ℝ (fun y => bend (L y / ℓ)) y).comp (A (r, y))) z =
      curl (fun y => (bendDeriv (L y / ℓ) * ℓ⁻¹) • η y) z := by
    simp only [curl, hev.fderiv_eq]
  rw [hcurl, curl_smul hφ.differentiableAt hηd, hφ.fderiv, smul_wedge, smul_wedge, smul_wedge,
    bendDeriv]
  set s := max (1 - L z / ℓ) 0
  have hs0 : 0 ≤ s := le_max_right _ _
  have hℓ0 : 0 < ℓ := hℓ.1
  have hs1 : s ≤ 1 := max_le (by linarith [div_nonneg hLz hℓ0.le]) zero_le_one
  have hwedge : m ^ 2 ≤ 4 * M' * -wedge (fderiv ℝ L z) (η z) :=
    (pow_le_pow_left₀ hm.le hmz 2).trans (norm_sq_le_neg_wedge (fun v => (hA2 r hr z hzU v).1)
      (fun v => (hA2 r hr z hzU v).2) (hAz.trans (le_max_left _ _)) _)
  have hcu : -(|K| + 1) ≤ curl η z := by linarith [neg_abs_le (curl η z), hKz, le_abs_self K]
  have hℓ2 : ℓ * (2 * M' * (|K| + 1)) ≤ m ^ 2 := (le_div_iff₀ (by positivity)).1 hℓ.2
  have hkey : ℓ * (|K| + 1) ≤ 2 * -wedge (fderiv ℝ L z) (η z) := by
    nlinarith
  have e : ℓ⁻¹ * (-(6 * s) * (ℓ⁻¹ * wedge (fderiv ℝ L z) (η z))) + 3 * s ^ 2 * ℓ⁻¹ * curl η z =
      3 * s * (ℓ⁻¹ ^ 2 * (2 * -wedge (fderiv ℝ L z) (η z) + s * (ℓ * curl η z))) := by
    field_simp
    ring
  rw [e]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  have h1 : -(ℓ * (|K| + 1)) ≤ ℓ * curl η z := by nlinarith
  have h2 : 0 ≤ ℓ * (|K| + 1) := by positivity
  nlinarith

end FurtherProofs.BorderedCells
