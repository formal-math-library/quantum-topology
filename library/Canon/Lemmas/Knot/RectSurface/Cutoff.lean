/-
Cut off corrections and supported transvections.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Cut off corrections and supported transvections

A map that vanishes to first order at a point, cut off near the point at the scale `ε`, tends to
zero with its derivative.  A transvection about a point is the end of a family of injective
immersions that is the identity away from the point: its cut-off is long in the direction of the
transvection and thin across it.

* `Knot.SpineModel.tendsto_cutoff`: the cut off map and its derivative.
* `Knot.SpineModel.exists_supported_transvection`: the supported transvection.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Knot.SpineModel

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The derivative of a bump is bounded. -/
theorem exists_norm_fderiv_bump_le [FiniteDimensional ℝ E] {c : E} (b : ContDiffBump c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖fderiv ℝ b x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((b.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (b.contDiff.continuous_fderiv (n := 1) one_ne_zero))
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun x => (hC x).trans (le_max_left _ _)⟩

/-- The function `g` cut off at the scale `ε` about `x₀`. -/
def cutoff [HasContDiffBump E] (x₀ : E) (b : ContDiffBump (0 : E)) (g : E → Y) (ε : ℝ) (x : E) :
    Y :=
  if 0 < ε then b (ε⁻¹ • (x - x₀)) • g x else 0

theorem cutoff_eq_of_le [HasContDiffBump E] {x₀ : E} (b : ContDiffBump (0 : E)) (g : E → Y)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ‖x - x₀‖ ≤ ε * b.rIn) :
    cutoff x₀ b g ε x = g x := by
  rw [cutoff, if_pos hε, b.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
  rwa [inv_mul_le_iff₀ hε]

theorem cutoff_eq_zero [HasContDiffBump E] {x₀ : E} (b : ContDiffBump (0 : E)) (g : E → Y)
    {ε : ℝ} {x : E} (hx : ε * b.rOut ≤ ‖x - x₀‖) : cutoff x₀ b g ε x = 0 := by
  rw [cutoff]
  split_ifs with hε
  · rw [b.zero_of_le_dist, zero_smul]
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      le_inv_mul_iff₀ hε]
    exact hx
  · rfl

theorem contDiffAt_cutoff [HasContDiffBump E] {x₀ : E} (b : ContDiffBump (0 : E)) {g : E → Y}
    {ε : ℝ} {x : E} (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (cutoff x₀ b g ε) x := by
  unfold cutoff
  split_ifs
  · exact (b.contDiff.contDiffAt.comp x
      ((contDiffAt_id.sub contDiffAt_const).const_smul ε⁻¹)).smul hg
  · exact contDiffAt_const

/-- **A cut off map that vanishes to first order tends to zero with its derivative**, and it is
zero near every other point. -/
theorem tendsto_cutoff [FiniteDimensional ℝ E] {x₀ : E} (b : ContDiffBump (0 : E)) {g : E → Y}
    (hg : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x) (hg' : ContinuousAt (fderiv ℝ g) x₀)
    (h0 : g x₀ = 0) (h1 : fderiv ℝ g x₀ = 0) (q : E) :
    (∀ᶠ z : ℝ × E in 𝓝 (0, q), DifferentiableAt ℝ (cutoff x₀ b g z.1) z.2) ∧
      Tendsto (fun z : ℝ × E => cutoff x₀ b g z.1 z.2) (𝓝 (0, q)) (𝓝 0) ∧
      Tendsto (fun z : ℝ × E => fderiv ℝ (cutoff x₀ b g z.1) z.2) (𝓝 (0, q)) (𝓝 0) ∧
      (q ≠ x₀ → ∀ᶠ z : ℝ × E in 𝓝 (0, q), cutoff x₀ b g z.1 z.2 = 0) := by
  have hz : q ≠ x₀ → ∀ᶠ z : ℝ × E in 𝓝 (0, q),
      ∀ᶠ x in 𝓝 z.2, cutoff x₀ b g z.1 x = 0 := fun hq => by
    have h : ∀ᶠ z : ℝ × E in 𝓝 (0, q), z.1 * b.rOut < ‖z.2 - x₀‖ :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [sub_eq_zero] using hq)
    filter_upwards [h] with z hz
    filter_upwards [continuousAt_const.eventually_lt
      (f := fun _ : E => z.1 * b.rOut) (g := fun x => ‖x - x₀‖) (by fun_prop) hz] with x hx
    exact cutoff_eq_zero b g hx.le
  rcases eq_or_ne q x₀ with rfl | hq
  swap
  · have hev := hz hq
    refine ⟨hev.mono fun z h => (differentiableAt_const (0 : Y)).congr_of_eventuallyEq
        (show cutoff x₀ b g z.1 =ᶠ[𝓝 z.2] fun _ => (0 : Y) from h),
      tendsto_const_nhds.congr' (hev.mono fun z h => h.self_of_nhds.symm),
      tendsto_const_nhds.congr' (hev.mono fun z h => ?_),
      fun _ => hev.mono fun z h => h.self_of_nhds⟩
    exact ((EventuallyEq.fderiv_eq h).trans (fderiv_const_apply (0 : Y))).symm
  obtain ⟨C, hC, hCb⟩ := exists_norm_fderiv_bump_le b
  have hsnd : Tendsto (fun z : ℝ × E => z.2) (𝓝 (0, q)) (𝓝 q) := continuous_snd.tendsto _
  have hdiff : ∀ᶠ z : ℝ × E in 𝓝 (0, q),
      DifferentiableAt ℝ (cutoff q b g z.1) z.2 := by
    filter_upwards [hsnd.eventually hg] with z hz
    unfold cutoff
    split_ifs
    · exact ((b.contDiff (n := 1)).differentiable one_ne_zero _
        |>.comp z.2 ((differentiableAt_id.sub_const q).const_smul z.1⁻¹)).smul hz
    · exact differentiableAt_const 0
  refine ⟨hdiff, ?_, ?_, fun h => absurd rfl h⟩
  · refine squeeze_zero_norm (a := fun z : ℝ × E => ‖g z.2‖) (fun z => ?_) ?_
    · rw [cutoff]
      split_ifs
      · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
      · simp
    · have := ((hg.self_of_nhds.continuousAt.tendsto.comp hsnd).norm)
      rwa [h0, norm_zero] at this
  · -- near the point the map is small against the distance
    refine NormedAddGroup.tendsto_nhds_zero.2 fun η hη => ?_
    set μ : ℝ := η / (2 * (1 + C * b.rOut))
    have hμ : 0 < μ := by have := b.rOut_pos; positivity
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and
      (((hg'.sub continuousAt_const).norm.tendsto).eventually (eventually_le_nhds (show
        ‖fderiv ℝ g q - fderiv ℝ g q‖ < μ by simpa using hμ))))
    filter_upwards [hsnd.eventually (Metric.ball_mem_nhds q hr)] with z hzb
    by_cases hpos : 0 < z.1
    swap
    · rw [show cutoff q b g z.1 = fun _ => (0 : Y) from funext fun x => if_neg hpos,
        fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact hη
    by_cases hfar : z.1 * b.rOut < ‖z.2 - q‖
    · have hev : cutoff q b g z.1 =ᶠ[𝓝 z.2] fun _ => (0 : Y) := by
        filter_upwards [continuousAt_const.eventually_lt
          (f := fun _ : E => z.1 * b.rOut) (g := fun x => ‖x - q‖) (by fun_prop) hfar] with x hx
        exact cutoff_eq_zero b g hx.le
      rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact hη
    rw [not_lt] at hfar
    have hgz : ‖g z.2‖ ≤ μ * ‖z.2 - q‖ := by
      have h := (convex_ball q r).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := μ)
        (fun y hy => (hball y hy).1) (fun y hy => by simpa [h1] using (hball y hy).2)
        (Metric.mem_ball_self hr) hzb
      simpa [h0] using h
    have hgd : ‖fderiv ℝ g z.2‖ ≤ μ := by simpa [h1] using (hball z.2 hzb).2
    have hb : HasFDerivAt (fun x => b (z.1⁻¹ • (x - q)))
        ((fderiv ℝ b (z.1⁻¹ • (z.2 - q))).comp (z.1⁻¹ • ContinuousLinearMap.id ℝ E)) z.2 :=
      (((b.contDiff (n := 1)).differentiable one_ne_zero) _).hasFDerivAt.comp z.2
        (((hasFDerivAt_id z.2).sub_const q).const_smul z.1⁻¹)
    have hd : HasFDerivAt (cutoff q b g z.1) _ z.2 :=
      (hb.smul (hball z.2 hzb).1.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun x => if_pos hpos)
    rw [hd.fderiv]
    have e1 : ‖(fderiv ℝ b (z.1⁻¹ • (z.2 - q))).comp (z.1⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤
        C * z.1⁻¹ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hCb _) ?_ (norm_nonneg _)
        hC.le)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
      exact mul_le_of_le_one_right (inv_nonneg.2 hpos.le) ContinuousLinearMap.norm_id_le
    refine ((norm_add_le _ _).trans (add_le_add (b := μ) (d := C * b.rOut * μ) ?_ ?_)).trans_lt ?_
    · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans hgd
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      refine (mul_le_mul e1 (hgz.trans (mul_le_mul_of_nonneg_left hfar hμ.le)) (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_)
      field_simp
    · have : μ * (2 * (1 + C * b.rOut)) = η := div_mul_cancel₀ _ (by
        have := b.rOut_pos; positivity)
      nlinarith

/-- **A transvection about a point, supported near it.** -/
theorem exists_supported_transvection [FiniteDimensional ℝ E] (p : E) {R : ℝ} (hR : 0 < R)
    (φ : E →L[ℝ] ℝ) {u : E} (hu : φ u = 0) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Injective (Φ t) ∧ ∀ x, Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, R ≤ dist x p → Φ t x = x) ∧
      ∀ᶠ x in 𝓝 p, Φ 1 x = x + φ (x - p) • u := by
  let bR : ContDiffBump (0 : E) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨C, hC, hCb⟩ := exists_norm_fderiv_bump_le bR
  set ε : ℝ := (2 * C * (‖u‖ + 1))⁻¹ with hεdef
  have hε : 0 < ε := by positivity
  have hεu : ε * (C * ‖u‖) < 1 := by
    rw [hεdef, inv_mul_lt_iff₀ (by positivity), mul_one]
    nlinarith [norm_nonneg u]
  let bε : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set h : E → ℝ := fun x => φ (x - p) * bε (φ (x - p)) * bR (x - p) with hhdef
  have hφs : ContDiff ℝ ∞ fun x : E => φ (x - p) := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hh : ContDiff ℝ ∞ h := ((hφs).mul (bε.contDiff.comp hφs)).mul
    (bR.contDiff.comp (contDiff_id.sub contDiff_const))
  have hhd : ∀ x, HasFDerivAt h (fderiv ℝ h x) x := fun x =>
    (hh.differentiable (by simp) x).hasFDerivAt
  -- along the transvection the factor varies slowly
  have hslow : ∀ x, |fderiv ℝ h x u| ≤ ε * (C * ‖u‖) := by
    intro x
    have hl : HasDerivAt (fun s : ℝ => h (x + s • u))
        (φ (x - p) * bε (φ (x - p)) * fderiv ℝ bR (x - p) u) 0 := by
      have e : ∀ s : ℝ, h (x + s • u) =
          φ (x - p) * bε (φ (x - p)) * bR (x - p + s • u) := fun s => by
        rw [hhdef]
        simp only [add_sub_right_comm, map_add, map_smul, hu, smul_zero, add_zero]
      simp only [e]
      refine HasDerivAt.const_mul _ (HasFDerivAt.comp_hasDerivAt_of_eq (l := ⇑bR) 0
        (((bR.contDiff (n := 1)).differentiable one_ne_zero) (x - p)).hasFDerivAt ?_
        (by simp))
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (x - p)
    have hl' : HasDerivAt (fun s : ℝ => h (x + s • u)) (fderiv ℝ h x u) 0 :=
      (hhd x).comp_hasDerivAt_of_eq 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x) (by simp)
    rw [hl'.unique hl, abs_mul]
    refine mul_le_mul ?_ (((fderiv ℝ bR (x - p)).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (hCb _) (norm_nonneg _))) (abs_nonneg _) hε.le
    rcases le_or_gt ε |φ (x - p)| with hbig | hsmall
    · rw [bε.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hbig), mul_zero,
        abs_zero]
      exact hε.le
    · rw [abs_mul, abs_of_nonneg bε.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) bε.le_one).trans hsmall.le
  refine ⟨fun t x => x + (t * h x) • u, contDiff_snd.add
    ((contDiff_fst.mul (hh.comp contDiff_snd)).smul contDiff_const), fun x => by simp,
    fun t ht => ?_, fun t x hx => ?_, ?_⟩
  · have hpos : ∀ x, 0 < 1 + t * fderiv ℝ h x u := fun x => by
      have h1 : |t * fderiv ℝ h x u| ≤ ε * (C * ‖u‖) := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hslow x)
      linarith [(abs_le.1 h1).1]
    refine ⟨fun x y hxy => ?_, fun x => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    · by_cases hu0 : u = 0
      · simpa [hu0] using hxy
      set s := t * h y - t * h x with hs
      have hxs : x = y + s • u := by
        rw [hs, sub_smul]
        refine eq_add_of_sub_eq ?_
        simp only at hxy
        linear_combination (norm := module) hxy
      have hmono : StrictMono fun σ : ℝ => σ + t * h (y + σ • u) := by
        refine strictMono_of_hasDerivAt_pos (f' := fun σ => 1 + t * fderiv ℝ h (y + σ • u) u)
          (fun σ => (hasDerivAt_id σ).add (((hhd _).comp_hasDerivAt σ ?_).const_mul t))
          fun σ => hpos _
        simpa using ((hasDerivAt_id σ).smul_const u).const_add y
      have hval : s + t * h (y + s • u) = 0 + t * h (y + (0 : ℝ) • u) := by
        rw [zero_smul, add_zero, ← hxs, hs]
        ring
      rw [hxs, hmono.injective hval, zero_smul, add_zero]
    · have hd : HasFDerivAt (fun x => x + (t * h x) • u)
          (ContinuousLinearMap.id ℝ E + (t • fderiv ℝ h x).smulRight u) x :=
        (hasFDerivAt_id x).add (((hhd x).const_mul t).smul_const u)
      rw [hd.fderiv] at hv
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul] at hv
      have hv' : v = -(t * fderiv ℝ h x v) • u := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv
      set c := t * fderiv ℝ h x v with hc
      have hc0 : c = 0 := by
        have := congrArg (fun w => t * fderiv ℝ h x w) hv'
        simp only [map_smul, smul_eq_mul, ← hc] at this
        have h2 : c * (1 + t * fderiv ℝ h x u) = 0 := by linear_combination this
        exact (mul_eq_zero.1 h2).resolve_right (hpos x).ne'
      rw [hv', hc0, neg_zero, zero_smul]
  · have : bR (x - p) = 0 := bR.zero_of_le_dist (by rwa [dist_zero_right, ← dist_eq_norm])
    simp [hhdef, this]
  · have h1 : Tendsto (fun x => x - p) (𝓝 p) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self p)
    have h2 : Tendsto (fun x => φ (x - p)) (𝓝 p) (𝓝 0) :=
      (φ.continuous.tendsto' 0 0 (map_zero φ)).comp h1
    filter_upwards [h1.eventually bR.eventuallyEq_one, h2.eventually bε.eventuallyEq_one]
      with x hx hx'
    simp only [Pi.one_apply] at hx hx'
    simp only [hhdef, hx, hx', one_mul, mul_one]

end Knot.SpineModel

end
