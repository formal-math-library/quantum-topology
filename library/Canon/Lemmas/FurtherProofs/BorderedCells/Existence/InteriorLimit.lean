/-
Limits of solutions of linear Cauchy-Riemann equations with converging coefficients.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth

/-!
# Interior regularity of limits

Smooth solutions of `∂ₛu + T ∂ₜu = 0` that converge locally uniformly, together with the
coefficients `T`, to a map `g` and `A (z, g z)`, with `A` smooth and `A² = -1`, have a smooth
limit that solves the quasilinear equation.  The coefficients need not converge with their
derivatives: on a small disc, in a frame, `T` is near to `i`, so the derivatives of the cut off
solutions are Cauchy in `L^p`, `p > 2`, and interior regularity applies to the limit.

## Main results

* `FurtherProofs.BorderedCells.exists_hasWeakPartial_of_tendsto`: the weak derivatives.
* `FurtherProofs.BorderedCells.contDiffOn_of_tendsto`: the smoothness of the limit.
-/

open Filter MeasureTheory Metric Set
open Complex (I)
open FloerAnalysis FloerAnalysis.GLUA
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.BorderedCells

attribute [local instance] isAddHaarMeasure_plane

variable {d : ℕ} {p : ℝ≥0∞} {z₀ : ℝ × ℝ} {C r δ : ℝ}

/-- The derivative of a cut off map. -/
theorem fderiv_bump_smul {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {w : ℝ × ℝ → Fin d → ℂ} (hw : ContDiffOn ℝ 1 w V) {z : ℝ × ℝ} (hz : z ∈ V) (v : ℝ × ℝ) :
    fderiv ℝ (fun y => χ y • w y) z v = χ z • fderiv ℝ w z v + fderiv ℝ χ z v • w z := by
  have h := ((hχ.differentiable (by simp)) z).hasFDerivAt.smul
    ((hw.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hz)).hasFDerivAt
  rw [show (fun y => χ y • w y) = χ • w from rfl, h.fderiv]
  simp

/-- A cut off map is continuously differentiable on the plane. -/
theorem contDiff_bump_smul {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hχV : tsupport χ ⊆ V) {w : ℝ × ℝ → Fin d → ℂ} (hw : ContDiffOn ℝ 1 w V) :
    ContDiff ℝ 1 fun y => χ y • w y := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport χ
  · exact (hχ.contDiffAt.of_le (by simp)).smul (hw.contDiffAt (hV.mem_nhds (hχV hz)))
  · refine contDiffAt_const (c := 0).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- **The estimate for a cut off solution** with coefficient near to `i`. -/
theorem eLpNorm_fderiv_cut_le (hC : IsAbsorptionConstant p d C) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδ : C * δ ≤ 1 / 4) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ closedBall z₀ r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hrV : closedBall z₀ r ⊆ V) {w : ℝ × ℝ → Fin d → ℂ}
    (hw : ContDiffOn ℝ 1 w V) {T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hT : ∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - T z x‖ ≤ δ * ‖x‖) {G : ℝ × ℝ → ℝ}
    (hG : MemLp G p volume) (hG0 : ∀ z, 0 ≤ G z)
    (hle : ∀ z ∈ closedBall z₀ r, ‖χ z • (fderiv ℝ w z (1, 0) + T z (fderiv ℝ w z (0, 1)))‖ +
      (1 + δ) * (|fderiv ℝ χ z (1, 0)| + |fderiv ℝ χ z (0, 1)|) * ‖w z‖ ≤ G z) :
    (eLpNorm (fun z => fderiv ℝ (fun y => χ y • w y) z (1, 0)) p volume).toReal ≤
        C * (eLpNorm G p volume).toReal ∧
      (eLpNorm (fun z => fderiv ℝ (fun y => χ y • w y) z (0, 1)) p volume).toReal ≤
        C * (eLpNorm G p volume).toReal := by
  set f : ℝ × ℝ → Fin d → ℂ := fun y => χ y • w y
  have hf : ContDiff ℝ 1 f := contDiff_bump_smul hχ hV (hχs.trans hrV) hw
  have hfs : tsupport f ⊆ tsupport χ := tsupport_smul_subset_left _ _
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall z₀ r).of_isClosed_subset (isClosed_tsupport f) (hfs.trans hχs)
  have hmem : ∀ v, MemLp (fun z => fderiv ℝ f z v) p volume := fun v =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hfc.fderiv_apply (𝕜 := ℝ) v)
  have hweak : ∀ v, HasWeakPartial univ v f fun z => fderiv ℝ f z v := fun v =>
    hasWeakPartial_fderiv hf.contDiffOn
  refine (hC z₀ r δ f _ _ (fun _ => 0) G hr hδ0 hδ MemLp.zero' hG (by simp) hf.continuous
    (hfs.trans hχs) (hmem _) (hmem _) (hweak _) (hweak _) (.of_forall fun z => ?_)).2
  rw [abs_of_nonneg (hG0 z)]
  by_cases hz : z ∈ closedBall z₀ r
  · rw [fderiv_bump_smul hχ hV hw (hrV hz), fderiv_bump_smul hχ hV hw (hrV hz)]
    refine (norm_cut_dbar_le hδ0 (hT z hz) rfl).trans ?_
    have := hle z hz
    simp only [abs_zero, zero_mul, add_zero]
    linarith
  · have h0 : z ∉ tsupport f := fun h => hz (hχs (hfs h))
    simp only [fderiv_of_notMem_tsupport ℝ h0, zero_apply, smul_zero, add_zero, norm_zero, abs_zero,
      mul_zero, zero_mul, zero_add]
    exact hG0 z

/-- The derivatives of a bump function are bounded. -/
theorem exists_bump_deriv_bound (χ : ContDiffBump z₀) (δ : ℝ) :
    ∃ M, ∀ z, (1 + δ) * (|fderiv ℝ χ z (1, 0)| + |fderiv ℝ χ z (0, 1)|) ≤ M := by
  have h : ∀ v, Continuous fun z => fderiv ℝ χ z v := fun v =>
    (χ.contDiff.continuous_fderiv (n := 1) one_ne_zero).clm_apply continuous_const
  have h1 : Continuous fun z => (1 + δ) * (|fderiv ℝ χ z (1, 0)| + |fderiv ℝ χ z (0, 1)|) :=
    continuous_const.mul ((h _).abs.add (h _).abs)
  obtain ⟨M, hM⟩ := HasCompactSupport.exists_bound_of_continuous
    (HasCompactSupport.intro χ.hasCompactSupport fun z hz => by
      simp [fderiv_of_notMem_tsupport ℝ hz]) h1
  exact ⟨M, fun z => (le_abs_self _).trans (hM z)⟩

/-- The function equal to a constant on a disc is in `L^p`. -/
theorem memLp_indicator_closedBall (p : ℝ≥0∞) (z₀ : ℝ × ℝ) (r c : ℝ) :
    MemLp ((closedBall z₀ r).indicator fun _ => c) p volume :=
  memLp_indicator_const p measurableSet_closedBall c (Or.inr measure_closedBall_lt_top.ne)

/-- **The weak derivatives of the limit.** Solutions that converge uniformly on a disc, with
coefficients near to `i` that converge uniformly, have a limit with weak derivatives in `L^p` on a
smaller disc, which satisfy the limit equation. -/
theorem exists_hasWeakPartial_of_tendsto [Fact (1 ≤ p)] (hC0 : 0 < C)
    (hC : IsAbsorptionConstant p d C) (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδ : C * δ ≤ 1 / 4)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hrV : closedBall z₀ r ⊆ V)
    {w : ℕ → ℝ × ℝ → Fin d → ℂ} {S : ℕ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {w₀ : ℝ × ℝ → Fin d → ℂ} {S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) V)
    (hS : ∀ n, ∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - S n z x‖ ≤ δ * ‖x‖)
    (heq : ∀ n, ∀ z ∈ closedBall z₀ r,
      fderiv ℝ (w n) z (1, 0) + S n z (fderiv ℝ (w n) z (0, 1)) = 0)
    (hwlim : TendstoUniformlyOn w w₀ atTop (closedBall z₀ r))
    (hSlim : TendstoUniformlyOn S S₀ atTop (closedBall z₀ r)) :
    ∃ a b : ℝ × ℝ → Fin d → ℂ, MemLp a p volume ∧ MemLp b p volume ∧
      HasWeakPartial (ball z₀ (r / 4)) (1, 0) w₀ a ∧ HasWeakPartial (ball z₀ (r / 4)) (0, 1) w₀ b ∧
      ∀ᵐ z ∂volume.restrict (ball z₀ (r / 4)), a z + S₀ z (b z) = 0 := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set χ₁ : ContDiffBump z₀ := ⟨r / 2, r, by positivity, by linarith⟩
  set χ₂ : ContDiffBump z₀ := ⟨r / 4, r / 3, by positivity, by linarith⟩
  have hs₁ : tsupport χ₁ ⊆ closedBall z₀ r := χ₁.tsupport_eq.le
  have hs₂ : tsupport χ₂ ⊆ closedBall z₀ r :=
    χ₂.tsupport_eq.le.trans (closedBall_subset_closedBall (by show r / 3 ≤ r; linarith))
  obtain ⟨M₁, hM₁⟩ := exists_bump_deriv_bound χ₁ δ
  obtain ⟨M₂, hM₂⟩ := exists_bump_deriv_bound χ₂ δ
  have hM₁0 : 0 ≤ M₁ := le_trans (by positivity) (hM₁ z₀)
  have hM₂0 : 0 ≤ M₂ := le_trans (by positivity) (hM₂ z₀)
  have hwc : ContinuousOn w₀ (closedBall z₀ r) :=
    hwlim.continuousOn (Frequently.of_forall fun n => (hw n).continuousOn.mono hrV)
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hwc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ (mem_closedBall_self hr.le))
  have hind : ∀ (c : ℝ) (z), 0 ≤ c → 0 ≤ (closedBall z₀ r).indicator (fun _ => c) z :=
    fun c z hc => indicator_nonneg (fun _ _ => hc) z
  set K := C * (eLpNorm ((closedBall z₀ r).indicator fun _ => M₁ * (B + 1)) p volume).toReal
  have hK0 : 0 ≤ K := by positivity
  have hK : ∀ᶠ n in atTop,
      (eLpNorm (fun z => fderiv ℝ (fun y => χ₁ y • w n y) z (0, 1)) p volume).toReal ≤ K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwlim 1 one_pos] with n hn
    refine (eLpNorm_fderiv_cut_le hC hr hδ0 hδ χ₁.contDiff hs₁ hV hrV (hw n) (hS n)
      (memLp_indicator_closedBall p z₀ r _) (fun z => hind _ z (by positivity)) fun z hz => ?_).2
    rw [heq n z hz, smul_zero, norm_zero, zero_add, indicator_of_mem hz]
    refine mul_le_mul (hM₁ z) ?_ (norm_nonneg _) hM₁0
    have h1 := hn z hz
    rw [dist_eq_norm, norm_sub_rev] at h1
    linarith [norm_le_norm_add_norm_sub' (w n z) (w₀ z), hB z hz]
  set Q := (eLpNorm ((closedBall z₀ r).indicator fun _ => M₂) p volume).toReal
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  have hf : ∀ n, ContDiff ℝ 1 fun y => χ₂ y • w n y := fun n =>
    contDiff_bump_smul χ₂.contDiff hV (hs₂.trans hrV) (hw n)
  have hcau : ∀ e > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)),
      (eLpNorm ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) -
        fun z => fderiv ℝ (fun y => χ₂ y • w m y) z v) p volume).toReal ≤ e := by
    intro e he
    set ε := e / (C * (K + Q) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hεe : C * (ε * K + ε * Q) ≤ e := by
      have h1 : ε * (C * (K + Q) + 1) = e := div_mul_cancel₀ _ (by positivity)
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((Metric.tendstoUniformlyOn_iff.1 hwlim (ε / 2)
      (half_pos hε0)).and (Metric.tendstoUniformlyOn_iff.1 hSlim (ε / 2) (half_pos hε0))).and hK)
    refine ⟨N, fun n hn m hm v hv => ?_⟩
    obtain ⟨⟨hn1, hn2⟩, -⟩ := hN n hn
    obtain ⟨⟨hm1, hm2⟩, hmK⟩ := hN m hm
    have hd1 : ∀ z ∈ closedBall z₀ r, ‖w n z - w m z‖ ≤ ε := fun z hz => by
      rw [← dist_eq_norm]
      exact (dist_triangle_left _ _ _).trans (by linarith [hn1 z hz, hm1 z hz])
    have hd2 : ∀ z ∈ closedBall z₀ r, ‖S n z - S m z‖ ≤ ε := fun z hz => by
      rw [← dist_eq_norm]
      exact (dist_triangle_left _ _ _).trans (by linarith [hn2 z hz, hm2 z hz])
    set D : ℝ × ℝ → Fin d → ℂ := fun z => fderiv ℝ (fun y => χ₁ y • w m y) z (0, 1)
    have hf₁ : ContDiff ℝ 1 fun y => χ₁ y • w m y :=
      contDiff_bump_smul χ₁.contDiff hV (hs₁.trans hrV) (hw m)
    have hD : MemLp D p volume :=
      ((hf₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((χ₁.hasCompactSupport.smul_right (f' := w m)).fderiv_apply (𝕜 := ℝ) _)
    set G : ℝ × ℝ → ℝ := fun z => ε * ‖D z‖ + ε * (closedBall z₀ r).indicator (fun _ => M₂) z
    have hG : MemLp G p volume :=
      (hD.norm.const_mul ε).add ((memLp_indicator_closedBall p z₀ r M₂).const_mul ε)
    have hG0 : ∀ z, 0 ≤ G z := fun z => by
      have := hind M₂ z hM₂0
      positivity
    have hGK : (eLpNorm G p volume).toReal ≤ ε * K + ε * Q := by
      refine (toReal_eLpNorm_le_add hp1 (hD.norm.const_mul ε)
        ((memLp_indicator_closedBall p z₀ r M₂).const_mul ε)
        (.of_forall fun z => norm_add_le _ _)).trans ?_
      rw [toReal_eLpNorm_const_mul hε0.le, toReal_eLpNorm_const_mul hε0.le, eLpNorm_norm]
      gcongr
    have key := eLpNorm_fderiv_cut_le (w := w n - w m) hC hr hδ0 hδ χ₂.contDiff hs₂ hV hrV
      ((hw n).sub (hw m)) (hS n) hG hG0 fun z hz => by
        have hdiff : ∀ k, DifferentiableAt ℝ (w k) z := fun k =>
          ((hw k).differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hrV hz))
        have h1 : ∀ v, fderiv ℝ (w n - w m) z v = fderiv ℝ (w n) z v - fderiv ℝ (w m) z v :=
          fun v => by rw [fderiv_sub (hdiff n) (hdiff m)]; rfl
        have h2 : fderiv ℝ (w n - w m) z (1, 0) + S n z (fderiv ℝ (w n - w m) z (0, 1)) =
            -((S n z - S m z) (fderiv ℝ (w m) z (0, 1))) := by
          have h3 := heq n z hz
          have h4 := heq m z hz
          rw [h1, h1, map_sub, sub_apply, eq_neg_of_add_eq_zero_left h3,
            eq_neg_of_add_eq_zero_left h4]
          abel
        refine add_le_add ?_ ?_
        · rcases eq_or_ne (χ₂ z) 0 with h0 | h0
          · rw [h0, zero_smul, norm_zero]
            positivity
          · have h5 : z ∈ ball z₀ (r / 3) := by
              have := χ₂.support_eq
              rw [← this]
              exact h0
            have h6 : D z = fderiv ℝ (w m) z (0, 1) := by
              have h7 : (fun y => χ₁ y • w m y) =ᶠ[𝓝 z] w m := by
                filter_upwards [χ₁.eventuallyEq_one_of_mem_ball
                  (ball_subset_ball (show r / 3 ≤ r / 2 by linarith) h5)] with y hy
                rw [hy, Pi.one_apply, one_smul]
              exact congrArg (fun L : ℝ × ℝ →L[ℝ] Fin d → ℂ => L (0, 1)) h7.fderiv_eq
            rw [h2, norm_smul, norm_neg, h6, Real.norm_eq_abs, abs_of_nonneg χ₂.nonneg]
            refine (mul_le_of_le_one_left (norm_nonneg _) χ₂.le_one).trans ?_
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hd2 z hz) (norm_nonneg _))
        · rw [indicator_of_mem hz, mul_comm ε]
          exact mul_le_mul (hM₂ z) (hd1 z hz) (norm_nonneg _) hM₂0
    have hsub : ∀ v, ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) -
        fun z => fderiv ℝ (fun y => χ₂ y • w m y) z v) =
        fun z => fderiv ℝ (fun y => χ₂ y • (w n - w m) y) z v := fun v => funext fun z => by
      have h1 : (fun y => χ₂ y • (w n - w m) y) =
          (fun y => χ₂ y • w n y) - fun y => χ₂ y • w m y := funext fun y => by simp [smul_sub]
      rw [h1, fderiv_sub ((hf n).differentiable one_ne_zero z)
        ((hf m).differentiable one_ne_zero z)]
      rfl
    rw [hsub]
    rcases hv with rfl | rfl
    · exact (key.1.trans (mul_le_mul_of_nonneg_left hGK hC0.le)).trans hεe
    · exact (key.2.trans (mul_le_mul_of_nonneg_left hGK hC0.le)).trans hεe
  have hmem : ∀ n v, MemLp (fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) p volume := fun n v =>
    (((hf n).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((χ₂.hasCompactSupport.smul_right (f' := w n)).fderiv_apply (𝕜 := ℝ) _)
  have hlim : ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ∃ a, MemLp a p volume ∧
      Tendsto (fun n => eLpNorm ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) - a) p volume)
        atTop (𝓝 0) := fun v hv =>
    exists_tendsto_eLpNorm_of_cauchy (fun n => hmem n v) fun e he =>
      (hcau e he).imp fun N hN n hn m hm => hN n hn m hm v hv
  obtain ⟨a, ha, hla⟩ := hlim (1, 0) (by simp)
  obtain ⟨b, hb, hlb⟩ := hlim (0, 1) (by simp)
  have hout : ∀ z ∉ closedBall z₀ r, χ₂ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hs₂ h)
  have hfl : Tendsto (fun n => eLpNorm ((fun y => χ₂ y • w n y) - fun y => χ₂ y • w₀ y) p volume)
      atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_uniform (isCompact_closedBall z₀ r)
      (.of_forall fun n z hz => by simp [hout z hz]) fun e he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwlim e he] with n hn z
    by_cases hz : z ∈ closedBall z₀ r
    · rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ₂.nonneg]
      refine (mul_le_of_le_one_left (norm_nonneg _) χ₂.le_one).trans ?_
      rw [← dist_eq_norm, dist_comm]
      exact (hn z hz).le
    · simp [hout z hz, he.le]
  have hf₀ : MemLp (fun y => χ₂ y • w₀ y) p volume := by
    refine Continuous.memLp_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
      χ₂.hasCompactSupport.smul_right
    by_cases hz : z ∈ tsupport χ₂
    · have h1 : closedBall z₀ r ∈ 𝓝 z := by
        refine closedBall_mem_nhds_of_mem ?_
        rw [χ₂.tsupport_eq, mem_closedBall] at hz
        exact mem_ball.2 (lt_of_le_of_lt hz (show r / 3 < r by linarith))
      exact χ₂.continuous.continuousAt.smul (hwc.continuousAt h1)
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(isClosed_tsupport χ₂).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hpart : ∀ {v : ℝ × ℝ} {a : ℝ × ℝ → Fin d → ℂ}, MemLp a p volume →
      Tendsto (fun n => eLpNorm ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) - a) p volume)
        atTop (𝓝 0) → HasWeakPartial (ball z₀ (r / 4)) v w₀ a := fun {v a} ha hla => by
    have h1 : HasWeakPartial univ v (fun y => χ₂ y • w₀ y) a :=
      HasWeakPartial.of_tendsto (p := p) (l := atTop)
        (f := fun n y => χ₂ y • w n y) (g := fun n z => fderiv ℝ (fun y => χ₂ y • w n y) z v)
        (fun n => hasWeakPartial_fderiv (hf n).contDiffOn)
        (fun n => ((hf n).continuous.memLp_of_hasCompactSupport
          χ₂.hasCompactSupport.smul_right).restrict _) (fun n => (hmem n v).restrict _)
        (hf₀.restrict _) (ha.restrict _) (by simpa [Measure.restrict_univ] using hfl)
        (by simpa [Measure.restrict_univ] using hla)
    refine (h1.mono (subset_univ _)).congr ?_ .rfl
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
    rw [χ₂.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  refine ⟨a, b, ha, hb, hpart ha hla, hpart hb hlb, ?_⟩
  obtain ⟨n₁, hn₁, e₁⟩ := exists_seq_ae_of_tendsto_eLpNorm hp0 (fun n => hmem n (1, 0)) ha hla
  obtain ⟨n₂, hn₂, e₂⟩ := exists_seq_ae_of_tendsto_eLpNorm hp0 (fun n => hmem (n₁ n) (0, 1)) hb
    (hlb.comp hn₁.tendsto_atTop)
  filter_upwards [ae_restrict_of_ae e₁, ae_restrict_of_ae e₂,
    self_mem_ae_restrict measurableSet_ball] with z h1 h2 hz
  have hzr : z ∈ closedBall z₀ r := ball_subset_closedBall (ball_subset_ball (by linarith) hz)
  have h3 : ∀ n v, fderiv ℝ (fun y => χ₂ y • w n y) z v = fderiv ℝ (w n) z v := fun n v => by
    have h4 : (fun y => χ₂ y • w n y) =ᶠ[𝓝 z] w n := by
      filter_upwards [χ₂.eventuallyEq_one_of_mem_ball hz] with y hy
      rw [hy, Pi.one_apply, one_smul]
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] Fin d → ℂ => L v) h4.fderiv_eq
  simp only [h3] at h1 h2
  have h5 := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin d → ℂ)
    (F := Fin d → ℂ)).continuous.continuousAt.tendsto.comp
      (((hSlim.tendsto_at hzr).comp (hn₁.comp hn₂).tendsto_atTop).prodMk_nhds h2)
  refine tendsto_nhds_unique ((h1.comp hn₂.tendsto_atTop).add h5) ?_
  exact tendsto_const_nhds.congr fun n => (heq _ z hzr).symm

/-- **Smoothness of the limit.** Solutions of linear Cauchy-Riemann equations that converge locally
uniformly, together with the coefficients, to `g` and `A (z, g z)`, where `A` is smooth with
`A² = -1`, have a smooth limit that solves the quasilinear equation. -/
theorem contDiffOn_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {O : Set ((ℝ × ℝ) × E)}
    (hO : IsOpen O) {A : (ℝ × ℝ) × E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A O)
    (hA2 : ∀ x ∈ O, ∀ v, A x (A x v) = -v) {u : ℕ → ℝ × ℝ → E} {T : ℕ → ℝ × ℝ → E →L[ℝ] E}
    {g : ℝ × ℝ → E} (hu : ∀ n, ContDiffOn ℝ 1 (u n) U)
    (heq : ∀ n, ∀ z ∈ U, fderiv ℝ (u n) z (1, 0) + T n z (fderiv ℝ (u n) z (0, 1)) = 0)
    (hmem : ∀ z ∈ U, (z, g z) ∈ O) (hlim : TendstoLocallyUniformlyOn u g atTop U)
    (hT : TendstoLocallyUniformlyOn T (fun z => A (z, g z)) atTop U) :
    ContDiffOn ℝ ∞ g U ∧
      ∀ z ∈ U, fderiv ℝ g z (1, 0) + A (z, g z) (fderiv ℝ g z (0, 1)) = 0 := by
  have hg : ContinuousOn g U :=
    hlim.continuousOn (Frequently.of_forall fun n => (hu n).continuousOn)
  have hAg : ContinuousOn (fun z => A (z, g z)) U :=
    hA.continuousOn.comp (continuousOn_id.prodMk hg) hmem
  suffices h : ∀ z₀ ∈ U, ∃ r > 0, ContDiffOn ℝ ∞ g (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r, fderiv ℝ g z (1, 0) + A (z, g z) (fderiv ℝ g z (0, 1)) = 0 by
    refine ⟨contDiffOn_of_locally_contDiffOn fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨r, hr, hcd, -⟩ := h z hz
      exact ⟨ball z r, isOpen_ball, mem_ball_self hr, hcd.mono inter_subset_right⟩
    · obtain ⟨r, hr, -, he⟩ := h z hz
      exact he z (mem_ball_self hr)
  intro z₀ hz₀
  obtain ⟨d, e, he⟩ := exists_complexFrame (A (z₀, g z₀)) (hA2 _ (hmem z₀ hz₀))
  set es : (Fin d → ℂ) →L[ℝ] E := (e.symm : (Fin d → ℂ) →L[ℝ] E) with hes
  set ec : E →L[ℝ] (Fin d → ℂ) := (e : E →L[ℝ] (Fin d → ℂ)) with hec
  set M : (E →L[ℝ] E) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (ContinuousLinearMap.compL ℝ (Fin d → ℂ) E (Fin d → ℂ) ec).comp
      ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) E E).flip es) with hM
  have hM' : ∀ L x, M L x = e (L (e.symm x)) := fun L x => by simp [hM, hes, hec]
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨C, hC0, hC⟩ := exists_absorbed_bound (p := 3) hp (by norm_num) d
  set δ : ℝ := 1 / (4 * C)
  have hδ0 : 0 < δ := by positivity
  have hδ : C * δ ≤ 1 / 4 := by
    simp only [δ]
    field_simp
    norm_num
  have hcont : ContinuousAt (fun z => M (A (z, g z))) z₀ :=
    M.continuous.continuousAt.comp (hAg.continuousAt (hU.mem_nhds hz₀))
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hU.mem_nhds hz₀)
    (Metric.tendsto_nhds.1 hcont (δ / 2) (half_pos hδ0)))
  have hK := isCompact_closedBall z₀ r
  have hTu := M.uniformContinuous.comp_tendstoUniformlyOn
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hT _ (fun z hz => (hrU hz).1) hK)
  have huu := ec.uniformContinuous.comp_tendstoUniformlyOn
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim _ (fun z hz => (hrU hz).1) hK)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hTu (δ / 2) (half_pos hδ0))
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hS : ∀ n, ∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - (M ∘ T (n + N)) z x‖ ≤ δ * ‖x‖ := by
    intro n z hz x
    have h1 : I • x = M (A (z₀, g z₀)) x := by rw [hM', he, e.apply_symm_apply]
    have h2 := hN (n + N) (Nat.le_add_left N n) z hz
    have h3 : dist (M (A (z, g z))) (M (A (z₀, g z₀))) < δ / 2 := (hrU hz).2
    have h4 := dist_triangle_left (M (A (z₀, g z₀))) (M (T (n + N) z)) (M (A (z, g z)))
    rw [h1, Function.comp_apply, ← sub_apply]
    refine ContinuousLinearMap.le_of_opNorm_le _ ?_ x
    rw [← dist_eq_norm]
    exact h4.trans (by linarith [show dist (M (A (z, g z))) (M (T (n + N) z)) < δ / 2 from h2])
  have heq' : ∀ n, ∀ z ∈ closedBall z₀ r, fderiv ℝ (ec ∘ u (n + N)) z (1, 0) +
      (M ∘ T (n + N)) z (fderiv ℝ (ec ∘ u (n + N)) z (0, 1)) = 0 := by
    intro n z hz
    have h1 : fderiv ℝ (ec ∘ u (n + N)) z = ec.comp (fderiv ℝ (u (n + N)) z) :=
      (ec.hasFDerivAt.comp z (((hu (n + N)).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hrU hz).1)).hasFDerivAt).fderiv
    rw [h1, Function.comp_apply, hM']
    simp only [ContinuousLinearMap.comp_apply, hec, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [← map_add, heq _ z (hrU hz).1, map_zero]
  obtain ⟨a, b, ha, hb, hwa, hwb, hab⟩ := exists_hasWeakPartial_of_tendsto (p := 3) hC0 hC hr hδ0.le
    hδ hU (fun z hz => (hrU hz).1) (w := fun n => ec ∘ u (n + N)) (S := fun n => M ∘ T (n + N))
    (w₀ := ec ∘ g) (S₀ := M ∘ fun z => A (z, g z))
    (fun n => ec.contDiff.comp_contDiffOn (hu _)) hS heq'
    (fun v hv => (tendsto_add_atTop_nat N).eventually (huu v hv))
    (fun v hv => (tendsto_add_atTop_nat N).eventually (hTu v hv))
  have hb4 : ball z₀ (r / 4) ⊆ U := fun z hz =>
    (hrU (ball_subset_closedBall (ball_subset_ball (by linarith) hz))).1
  have hg' : (fun z => es ((ec ∘ g) z)) = g := funext fun z => by simp [hes, hec]
  refine ⟨r / 4, by positivity, contDiffOn_of_weak_quasilinear (p := 3) hp (by norm_num) isOpen_ball
    hO hA (B := fun _ => 0) contDiffOn_const hA2 (hg.mono hb4) (fun z hz => hmem z (hb4 hz))
    (gs := fun z => es (a z)) (gt := fun z => es (b z))
    (fun K _ _ => es.comp_memLp' (ha.restrict K)) (fun K _ _ => es.comp_memLp' (hb.restrict K))
    (hg' ▸ hwa.clm_comp es) (hg' ▸ hwb.clm_comp es) ?_⟩
  filter_upwards [hab] with z hz
  apply e.injective
  rw [map_add, map_zero, ← hz, Function.comp_apply, hM']
  simp [hes]

end FurtherProofs.BorderedCells
