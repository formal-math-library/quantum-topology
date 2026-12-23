/-
The logarithmic pole of a pluriharmonic function along a graph.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Green
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Logarithmic poles of pluriharmonic functions

A pluriharmonic function off the graph of a continuous function may have a logarithmic pole there.
The flux through a circle round the pole gives its coefficient.  The flux is the same at all points
of the graph, so one multiple of the logarithm of the distance takes the pole away.

## Main result

* `FurtherNotions.HitchinFormula.exists_abs_sub_log_le`
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Real

namespace FurtherNotions.HitchinFormula

/-- The derivative of the real part of a holomorphic function. -/
theorem hasFDerivAt_re {F : ℂ → ℂ} {F' w : ℂ} (h : HasDerivAt F F' w) :
    HasFDerivAt (fun x => (F x).re) (Complex.reCLM ∘L (F' • (1 : ℂ →L[ℝ] ℂ))) w :=
  Complex.reCLM.hasFDerivAt.comp w h.complexToReal_fderiv

/-- The derivative of the logarithm of the distance from a point. -/
theorem hasFDerivAt_log_norm_sub {p w : ℂ} (h : w ≠ p) :
    HasFDerivAt (fun x => Real.log ‖x - p‖) (Complex.reCLM ∘L ((w - p)⁻¹ • (1 : ℂ →L[ℝ] ℂ))) w := by
  have h0 : w - p ≠ 0 := sub_ne_zero.2 h
  have h1 : HasDerivAt (fun x => Complex.log ((x - p) / (w - p))) (w - p)⁻¹ w := by
    have := (((hasDerivAt_id w).sub_const p).div_const (w - p)).clog (by simp [h0])
    simpa [h0] using this
  refine ((hasFDerivAt_re h1).add_const (Real.log ‖w - p‖)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with x hx
  rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
    (norm_ne_zero_iff.2 h0), sub_add_cancel]

/-- A harmonic function on a punctured disc that differs from a multiple of the logarithm by a
bounded function is that multiple and the real part of a holomorphic function on the disc. -/
theorem exists_eq_log_add_re {h : ℂ → ℝ} {R : ℝ} {p : ℂ} (hp : p ∈ ball (0 : ℂ) R)
    (hh : ∀ w ∈ ball (0 : ℂ) R, w ≠ p → HarmonicAt h w) {a C : ℝ}
    (hC : ∀ᶠ w in 𝓝[≠] p, |h w - a * Real.log ‖w - p‖| ≤ C) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧
      ∀ w ∈ ball (0 : ℂ) R, w ≠ p → h w = a * Real.log ‖w - p‖ + (F w).re := by
  have hu : ∀ w ∈ ball (0 : ℂ) R, w ≠ p → HarmonicAt (h - a • fun w => Real.log ‖w - p‖) w :=
    fun w hw hwp => (hh w hw hwp).sub (AnalyticAt.harmonicAt_log_norm (f := (· - p))
      (by fun_prop) (sub_ne_zero.2 hwp)).const_smul
  set u := h - a • fun w => Real.log ‖w - p‖ with hudef
  obtain ⟨s, hs, hsR⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (isOpen_ball.mem_nhds hp) (mem_nhdsWithin_iff_eventually.1 hC))
  obtain ⟨k, hk, huk⟩ := FloerAnalysis.exists_harmonicAt_of_bounded hs
    (fun z hz hzp => hu z (hsR hz).1 hzp) (fun z hz hzp => (hsR hz).2 hzp)
  have hU : HarmonicOnNhd (Function.update u p (k p)) (ball 0 R) := by
    intro w hw
    rcases eq_or_ne w p with rfl | hwp
    · refine (harmonicAt_congr_nhds ?_).2 hk
      filter_upwards [eventually_nhdsWithin_iff.1 huk] with x hx
      rcases eq_or_ne x w with rfl | hxw
      · simp
      · rw [Function.update_of_ne hxw, hx hxw]
    · refine (harmonicAt_congr_nhds ?_).2 (hu w hw hwp)
      filter_upwards [isOpen_ne.mem_nhds hwp] with x hx using Function.update_of_ne hx _ _
  obtain ⟨F, hF, he⟩ := hU.exists_analyticOnNhd_ball_re_eq
  refine ⟨F, hF, fun w hw hwp => ?_⟩
  have := he hw
  simp only [Function.update_of_ne hwp, hudef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- The flux of such a function through a circle round its pole is `2 π` times the coefficient. -/
theorem integral_fderiv_circle {h : ℂ → ℝ} {F : ℂ → ℂ} {R ρ a : ℝ} {p : ℂ} (hρR : ρ < R)
    (hp : p ∈ ball (0 : ℂ) ρ) (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (hh : ∀ w ∈ ball (0 : ℂ) R, w ≠ p → h w = a * Real.log ‖w - p‖ + (F w).re) :
    ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ h (circleMap 0 ρ θ) (circleMap 0 ρ θ) = 2 * π * a := by
  have hρ : 0 < ρ := pos_of_mem_ball hp
  have hne : ∀ w ∈ sphere (0 : ℂ) ρ, w ≠ p := fun w hw h => by
    rw [h, mem_sphere] at hw
    exact (mem_ball.1 hp).ne hw
  have hR : ∀ w ∈ sphere (0 : ℂ) ρ, w ∈ ball (0 : ℂ) R := fun w hw =>
    (mem_sphere.1 hw).trans_lt hρR
  set G : ℂ → ℂ := fun w => a * (w - p)⁻¹ + deriv F w with hG
  have hd : ∀ w ∈ sphere (0 : ℂ) ρ, fderiv ℝ h w w = (G w * w).re := by
    intro w hw
    have h1 := ((hasFDerivAt_log_norm_sub (hne w hw)).const_mul a).add
      (hasFDerivAt_re (hF w (hR w hw)).differentiableAt.hasDerivAt)
    rw [(h1.congr_of_eventuallyEq ?_).fderiv]
    · simp [hG, add_mul, mul_assoc]
    · filter_upwards [isOpen_ball.mem_nhds (hR w hw), isOpen_ne.mem_nhds (hne w hw)] with x hx hxp
        using hh x hx hxp
  have hc : ContinuousOn G (sphere 0 ρ) := by
    refine (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun w hw => sub_ne_zero.2 (hne w hw))).add ?_
    exact fun w hw => (hF w (hR w hw)).deriv.continuousAt.continuousWithinAt
  have hi : ∮ w in C(0, ρ), G w = a * (2 * π * Complex.I) := by
    rw [circleIntegral.integral_add]
    · rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hp,
        circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ.le, add_zero]
      exact fun w hw => (hF w (hR w hw)).differentiableAt.hasDerivAt.hasDerivWithinAt
    · refine ContinuousOn.circleIntegrable hρ.le (continuousOn_const.mul (ContinuousOn.inv₀
        (by fun_prop) fun w hw => sub_ne_zero.2 (hne w hw)))
    · exact ContinuousOn.circleIntegrable hρ.le
        fun w hw => (hF w (hR w hw)).deriv.continuousAt.continuousWithinAt
  have hcm : ∀ θ, circleMap 0 ρ θ ∈ sphere (0 : ℂ) ρ := fun θ => circleMap_mem_sphere _ hρ.le θ
  have key : ∫ θ in (0 : ℝ)..2 * π, G (circleMap 0 ρ θ) * circleMap 0 ρ θ = 2 * π * a := by
    rw [circleIntegral] at hi
    have : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • G (circleMap 0 ρ θ) =
        Complex.I * (G (circleMap 0 ρ θ) * circleMap 0 ρ θ) := fun θ => by
      rw [deriv_circleMap, smul_eq_mul]; ring
    simp only [this] at hi
    rw [intervalIntegral.integral_const_mul] at hi
    refine mul_left_cancel₀ Complex.I_ne_zero (hi.trans (by ring))
  have hint : IntervalIntegrable (fun θ => G (circleMap 0 ρ θ) * circleMap 0 ρ θ) volume 0
      (2 * π) :=
    ((hc.comp_continuous (continuous_circleMap 0 ρ) hcm).mul
      (continuous_circleMap 0 ρ)).intervalIntegrable _ _
  have := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply, key] at this
  rw [intervalIntegral.integral_congr fun θ _ => hd _ (hcm θ), this]
  simp

/-- Inside a circle round the pole such a function differs from the multiple of the logarithm no
more than on the circle. -/
theorem abs_sub_log_le_of_sphere {h : ℂ → ℝ} {F : ℂ → ℂ} {R ρ a M : ℝ} {p : ℂ} (hρR : ρ < R)
    (hp : p ∈ ball (0 : ℂ) ρ) (hF : AnalyticOnNhd ℂ F (ball 0 R))
    (hh : ∀ w ∈ ball (0 : ℂ) R, w ≠ p → h w = a * Real.log ‖w - p‖ + (F w).re)
    (hM : ∀ w ∈ sphere (0 : ℂ) ρ, |h w - a * Real.log ‖w - p‖| ≤ M) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) ρ) (hwp : w ≠ p) : |h w - a * Real.log ‖w - p‖| ≤ M := by
  have hρ : 0 < ρ := pos_of_mem_ball hp
  have hne : ∀ w ∈ sphere (0 : ℂ) ρ, w ≠ p := fun w hw h => by
    rw [h, mem_sphere] at hw
    exact (mem_ball.1 hp).ne hw
  have hR : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) R := closedBall_subset_ball hρR
  have hs : ∀ w ∈ sphere (0 : ℂ) ρ, |(F w).re| ≤ M := fun w hw => by
    have := hM w hw
    rwa [hh w (hR (sphere_subset_closedBall hw)) (hne w hw), add_sub_cancel_left] at this
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) → c * (F w).re ≤ M := by
    intro c hc
    have h1 : ‖Complex.exp (c * F w)‖ ≤ Real.exp M := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ)
        (f := fun x => Complex.exp (c * F x)) isBounded_ball ?_ (fun z hz => ?_) ?_
      · refine DifferentiableOn.diffContOnCl fun z hz => ?_
        rw [closure_ball _ hρ.ne'] at hz
        exact ((hF z (hR hz)).differentiableAt.const_mul _).cexp.differentiableWithinAt
      · rw [frontier_ball _ hρ.ne'] at hz
        rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_ofReal_mul]
        rcases hc with rfl | rfl
        · simpa using (abs_le.1 (hs z hz)).2
        · linarith [(abs_le.1 (hs z hz)).1]
      · rwa [closure_ball _ hρ.ne']
    rwa [Complex.norm_exp, Real.exp_le_exp, Complex.re_ofReal_mul] at h1
  rw [hh w (hR hw) hwp, add_sub_cancel_left]
  exact abs_le.2 ⟨by linarith [key (-1) (.inr rfl)], by linarith [key 1 (.inl rfl)]⟩

section Pluriharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The second derivative of a restriction to a line of the second factor. -/
theorem fderiv_fderiv_slice {H : E × ℂ → ℝ} {z : E} {w : ℂ} (h : ContDiffAt ℝ 2 H (z, w))
    (a b : ℂ) : fderiv ℝ (fderiv ℝ fun x => H (z, x)) w a b =
      fderiv ℝ (fderiv ℝ H) (z, w) (0, a) (0, b) := by
  have hj : HasFDerivAt (fun x : ℂ => (z, x)) (ContinuousLinearMap.inr ℝ E ℂ) w :=
    hasFDerivAt_prodMk_right z w
  have h1 : fderiv ℝ (fun x => H (z, x)) =ᶠ[𝓝 w]
      fun x => (fderiv ℝ H (z, x)).comp (ContinuousLinearMap.inr ℝ E ℂ) := by
    have := hj.continuousAt.eventually (h.eventually (by simp))
    filter_upwards [this] with x hx
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x)).fderiv
  have h2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (z, w)) (z, w) :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((ContinuousLinearMap.compL ℝ ℂ (E × ℂ) ℝ).flip
    (ContinuousLinearMap.inr ℝ E ℂ)).hasFDerivAt.comp w (h2.comp w hj)
  rw [(HasFDerivAt.congr_of_eventuallyEq h3 h1).fderiv]
  simp

/-- The flux through a circle in the second factor does not depend on the point of the first. -/
theorem integral_fderiv_circle_eq {H : E × ℂ → ℝ} {ρ : ℝ} {z v : E} (hρ : 0 ≤ ρ)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ sphere (0 : ℂ) ρ, ContDiffAt ℝ 2 H (z + s • v, w) ∧
      ∀ u, fderiv ℝ (fderiv ℝ H) (z + s • v, w) u u +
        fderiv ℝ (fderiv ℝ H) (z + s • v, w) (Complex.I • u) (Complex.I • u) = 0) :
    ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ H (z + v, circleMap 0 ρ θ) (0, circleMap 0 ρ θ) =
      ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ H (z, circleMap 0 ρ θ) (0, circleMap 0 ρ θ) := by
  have hγ : ∀ x : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => (z + x.1 • v, circleMap 0 ρ x.2)) _ x :=
    fun x => ((hasFDerivAt_fst.smul_const v).const_add z).prodMk
      ((hasDerivAt_circleMap 0 ρ x.2).hasFDerivAt.comp x hasFDerivAt_snd)
  have hd : ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → HasFDerivAt
      (fun x : ℝ × ℝ => fderiv ℝ H (z + x.1 • v, circleMap 0 ρ x.2)) _ x := fun x hx =>
    (((hH x.1 hx _ (circleMap_mem_sphere _ hρ x.2)).1.fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp x (hγ x)
  have hf : ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → HasFDerivAt (fun x : ℝ × ℝ =>
      fderiv ℝ H (z + x.1 • v, circleMap 0 ρ x.2) (0, circleMap 0 ρ x.2)) _ x := fun x hx =>
    (hd x hx).clm_apply ((hasFDerivAt_const (0 : E) x).prodMk
      ((hasDerivAt_circleMap 0 ρ x.2).hasFDerivAt.comp x hasFDerivAt_snd))
  have hg : ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → HasFDerivAt (fun x : ℝ × ℝ =>
      fderiv ℝ H (z + x.1 • v, circleMap 0 ρ x.2) (Complex.I • v, 0)) _ x := fun x hx =>
    (hd x hx).clm_apply (hasFDerivAt_const (Complex.I • v, (0 : ℂ)) x)
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable _ _ _ _ 0 0 1 (2 * π) ∅
    countable_empty (fun x hx => (hf x (by simpa using hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (by simpa using hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (by simpa using Ioo_subset_Icc_self hx.1.1))
    (fun x hx => hg x (by simpa using Ioo_subset_Icc_self hx.1.1))
  have hzero : ∀ (a : ℝ) (θ : ℝ), a ∈ Icc (0 : ℝ) 1 →
      fderiv ℝ (fderiv ℝ H) (z + a • v, circleMap 0 ρ θ) (v, 0) (0, circleMap 0 ρ θ) +
        fderiv ℝ (fderiv ℝ H) (z + a • v, circleMap 0 ρ θ) (0, circleMap 0 ρ θ * Complex.I)
          (Complex.I • v, 0) = 0 := by
    intro a θ ha
    obtain ⟨h1, h2⟩ := hH a ha _ (circleMap_mem_sphere _ hρ θ)
    have hs := (h1.isSymmSndFDerivAt (by simp))
    have h3 := h2 ((v, 0) + (0, circleMap 0 ρ θ))
    have h4 := h2 (v, 0)
    have h5 := h2 (0, circleMap 0 ρ θ)
    have h6 := hs.eq (v, 0) (0, circleMap 0 ρ θ)
    have h7 := hs.eq (Complex.I • (v, 0)) (Complex.I • (0, circleMap 0 ρ θ))
    simp only [smul_add, map_add, _root_.add_apply] at h3
    rw [mul_comm, ← smul_eq_mul]
    have e1 : (Complex.I • v, (0 : ℂ)) = Complex.I • (v, (0 : ℂ)) := by simp
    have e2 : ((0 : E), Complex.I • circleMap 0 ρ θ) = Complex.I • ((0 : E), circleMap 0 ρ θ) := by
      simp
    rw [e1, e2]
    linarith
  have hper : circleMap 0 ρ (2 * π) = circleMap 0 ρ 0 := by simpa using periodic_circleMap 0 ρ 0
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, zero_smul, zero_add,
    Prod.mk_zero_zero, map_zero, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply, one_smul, ContinuousLinearMap.comp_zero, zero_le_one,
    uIcc_of_le, hper, sub_self, add_zero] at key
  have h1 := key ((integrableOn_zero (ε' := ℝ)).congr_fun (fun x hx => (hzero x.1 x.2 hx.1).symm)
    (measurableSet_Icc.prod measurableSet_uIcc))
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_] at h1
  · simp only [intervalIntegral.integral_zero] at h1
    linarith
  · rw [uIcc_of_le zero_le_one] at hx
    simp [hzero x _ hx]

/-- The restriction of a pluriharmonic function to a line of the second factor is harmonic. -/
theorem harmonicAt_slice {H : E × ℂ → ℝ} {z : E} {w : ℂ} (hH : ∀ᶠ x in 𝓝 w,
    ContDiffAt ℝ 2 H (z, x) ∧ ∀ v, fderiv ℝ (fderiv ℝ H) (z, x) v v +
      fderiv ℝ (fderiv ℝ H) (z, x) (Complex.I • v) (Complex.I • v) = 0) :
    HarmonicAt (fun x => H (z, x)) w := by
  refine ⟨hH.self_of_nhds.1.comp w (by fun_prop), ?_⟩
  filter_upwards [hH] with x hx
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_fderiv_slice hx.1]
  simpa using hx.2 (0, 1)

end Pluriharmonic

/-- **The coefficient of a logarithmic pole is constant.**  Let a function be pluriharmonic off the
graph of `g`, with a logarithmic pole at `g z` for the points `z` of a dense set.  Then it differs
by a bounded function from one multiple of the logarithm of `w - g z`. -/
theorem exists_abs_sub_log_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {H : E × ℂ → ℝ} {g : E → ℂ} {z₀ : E} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hg : ContinuousOn g (ball z₀ δ)) (hgr : MapsTo g (ball z₀ δ) (ball 0 r))
    (hH : ∀ z ∈ ball z₀ δ, ∀ w ∈ ball (0 : ℂ) (2 * r), w ≠ g z → ContDiffAt ℝ 2 H (z, w) ∧
      ∀ v, fderiv ℝ (fderiv ℝ H) (z, w) v v +
        fderiv ℝ (fderiv ℝ H) (z, w) (Complex.I • v) (Complex.I • v) = 0)
    {D : Set E} (hD : ball z₀ δ ⊆ closure D)
    (hlog : ∀ z ∈ D ∩ ball z₀ δ, ∃ a C : ℝ, ∀ᶠ w in 𝓝[≠] g z,
      |H (z, w) - a * Real.log ‖w - g z‖| ≤ C) :
    ∃ a C : ℝ, ∀ z ∈ ball z₀ (δ / 2), ∀ w ∈ ball (0 : ℂ) r, w ≠ g z →
      |H (z, w) - a * Real.log ‖w - g z‖| ≤ C := by
  obtain ⟨ρ, hrρ, hρr⟩ := exists_between (show r < 2 * r by linarith)
  have hsph : ∀ z ∈ ball z₀ δ, ∀ w ∈ sphere (0 : ℂ) ρ, w ∈ ball (0 : ℂ) (2 * r) ∧ w ≠ g z := by
    intro z hz w hw
    refine ⟨(mem_sphere.1 hw).trans_lt hρr, fun h => ?_⟩
    have := mem_ball.1 (hgr hz)
    rw [← h, mem_sphere.1 hw] at this
    linarith
  set Φ : E → ℝ := fun z => ∫ θ in (0 : ℝ)..2 * π,
    fderiv ℝ H (z, circleMap 0 ρ θ) (0, circleMap 0 ρ θ) with hΦ
  have hconst : ∀ z ∈ ball z₀ δ, Φ z = Φ z₀ := by
    intro z hz
    have := integral_fderiv_circle_eq (H := H) (ρ := ρ) (z := z₀) (v := z - z₀) (hr.trans hrρ).le
      fun s hs w hw => by
        have hz' : z₀ + s • (z - z₀) ∈ ball z₀ δ :=
          (convex_ball z₀ δ).add_smul_sub_mem (mem_ball_self hδ) hz hs
        exact hH _ hz' _ (hsph _ hz' _ hw).1 (hsph _ hz' _ hw).2
    simpa [hΦ] using this
  have hpole : ∀ z ∈ D ∩ ball z₀ δ, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 (2 * r)) ∧
      ∀ w ∈ ball (0 : ℂ) (2 * r), w ≠ g z →
        H (z, w) = Φ z₀ / (2 * π) * Real.log ‖w - g z‖ + (F w).re := by
    rintro z ⟨hzD, hz⟩
    obtain ⟨a, C, hC⟩ := hlog z ⟨hzD, hz⟩
    have hgz : g z ∈ ball (0 : ℂ) (2 * r) := ball_subset_ball (by linarith) (hgr hz)
    obtain ⟨F, hF, he⟩ := exists_eq_log_add_re (h := fun w => H (z, w)) hgz
      (fun w hw hwg => harmonicAt_slice (by
        filter_upwards [isOpen_ball.mem_nhds hw, isOpen_ne.mem_nhds hwg] with x hx hxg
          using hH z hz x hx hxg)) hC
    have hflux := integral_fderiv_circle hρr (ball_subset_ball hrρ.le (hgr hz)) hF he
    have ha : Φ z₀ = 2 * π * a := by
      rw [← hconst z hz, ← hflux]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h1 := hsph z hz _ (circleMap_mem_sphere 0 (hr.trans hrρ).le θ)
      have h2 := ((hH z hz _ h1.1 h1.2).1.differentiableAt (by simp)).hasFDerivAt.comp
        (circleMap 0 ρ θ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (circleMap 0 ρ θ))
      simp [show (fun w => H (z, w)) = H ∘ fun w => (z, w) from rfl, h2.fderiv]
    refine ⟨F, hF, fun w hw hwg => ?_⟩
    rw [ha, mul_div_cancel_left₀ _ (by positivity)]
    exact he w hw hwg
  set a := Φ z₀ / (2 * π)
  have := FiniteDimensional.proper ℂ E
  have hsub : closedBall z₀ (δ / 2) ⊆ ball z₀ δ := closedBall_subset_ball (by linarith)
  have hcont : ∀ z ∈ ball z₀ δ, ∀ w ∈ ball (0 : ℂ) (2 * r), w ≠ g z →
      ContinuousAt (fun x : E × ℂ => H x - a * Real.log ‖x.2 - g x.1‖) (z, w) := by
    intro z hz w hw hwg
    refine (hH z hz w hw hwg).1.continuousAt.sub (continuousAt_const.mul (ContinuousAt.log
      (continuousAt_snd.sub ?_).norm (norm_ne_zero_iff.2 (sub_ne_zero.2 hwg))))
    exact (hg.continuousAt (isOpen_ball.mem_nhds hz)).comp_of_eq continuousAt_fst rfl
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ (δ / 2)).prod
    (isCompact_sphere (0 : ℂ) ρ)).exists_bound_of_continuousOn
    (f := fun x : E × ℂ => H x - a * Real.log ‖x.2 - g x.1‖) fun x hx =>
      (hcont x.1 (hsub hx.1) x.2 (hsph _ (hsub hx.1) _ hx.2).1
        (hsph _ (hsub hx.1) _ hx.2).2).continuousWithinAt
  refine ⟨a, C, fun z hz w hw hwg => ?_⟩
  by_contra hlt
  have hz' : z ∈ ball z₀ δ := hsub (ball_subset_closedBall hz)
  have hw' : w ∈ ball (0 : ℂ) (2 * r) := ball_subset_ball (by linarith) hw
  have h1 : ∀ᶠ x in 𝓝 z, C < |H (x, w) - a * Real.log ‖w - g x‖| :=
    ((hcont z hz' w hw' hwg).comp_of_eq (g := fun x : E × ℂ => H x - a * Real.log ‖x.2 - g x.1‖)
      (f := fun x => (x, w)) (by fun_prop) rfl).abs.eventually (lt_mem_nhds (not_le.1 hlt))
  have h2 : ∀ᶠ x in 𝓝 z, w ≠ g x :=
    (hg.continuousAt (isOpen_ball.mem_nhds hz')).eventually ((isOpen_ne_fun
      continuous_const continuous_id).mem_nhds hwg)
  obtain ⟨x, hxD, hx1, hx2, hx3⟩ := (mem_closure_iff_frequently.1 (hD hz')).and_eventually
    (h1.and (h2.and (isOpen_ball.mem_nhds hz))) |>.exists
  have hx : x ∈ closedBall z₀ (δ / 2) := ball_subset_closedBall hx3
  obtain ⟨F, hF, he⟩ := hpole x ⟨hxD, hsub hx⟩
  exact hx1.not_ge (abs_sub_log_le_of_sphere hρr (ball_subset_ball hrρ.le (hgr (hsub hx))) hF he
    (fun y hy => hC (x, y) ⟨hx, hy⟩) (closedBall_subset_closedBall hrρ.le
      (ball_subset_closedBall hw)) hx2)

end FurtherNotions.HitchinFormula
