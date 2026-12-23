/-
Phases of gauge transformations from smoothing operators on one-forms.
-/
import Canon.MonopoleFloer.Configuration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.BallPhases
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SmoothingTranspose
import Canon.Lemmas.SeibergWitten.GaugeEquivariance

/-!
# Phases of gauge transformations

A map `g` from a closed connected three-manifold to the circle is a constant times `exp (i A a)` on
the sets of a finite cover, with smoothing operators `A` that depend on the set only, for the
one-form `a = g⁻¹ dg / i`.  The constant is the same for all sets.

## Main results

* `FurtherProofs.MonopoleKnot.exists_phases`: the operators.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Manifold Metric MonopoleFloer Manifold.SobolevEmbedding

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable (e) in
/-- The one-form `g⁻¹ dg / i`. -/
private def phaseForm (g : Y → ℂ) (x : Y) (i : Fin 3) : ℝ :=
  ((g x)⁻¹ * frameDeriv e i g x).im

variable [IsManifold (𝓡 3) ∞ Y]

private theorem contMDiff_phaseForm (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (phaseForm e g) :=
  contMDiff_pi_space.2 fun i => Complex.imCLM.contMDiff.comp
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) (inv_mem_gaugeGroup hg).1
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hg.1))

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The phase near a point.** -/
private theorem exists_local_phase (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (x₀ : Y) :
    ∃ N ∈ 𝓝 x₀, ∃ A : (Y → Fin 3 → ℝ) → Y → ℝ, IsSmoothing e A ∧ ∀ g ∈ gaugeGroup Y, ∃ c : ℂ,
      ∀ y ∈ N, g y = c * Complex.exp (A (phaseForm e g) y * Complex.I) := by
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction (𝓡 3) x₀) := inferInstance
  set φ := extChartAt (𝓡 3) x₀
  set r := f.rIn
  have hr : 0 < r := f.rIn_pos
  have hf : IsChartCutoff x₀ f := ⟨f.contMDiff, f.hasCompactSupport,
    f.tsupport_subset_extChartAt_source⟩
  obtain ⟨C, hC, hfC⟩ := exists_coefficients (V := ℂ) he hf
  let b : ContDiffBump (φ x₀) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  set ρ := b.normed volume
  have hρ : ContDiff ℝ ∞ ρ := b.contDiff_normed
  set κ : Fin 3 → Space × Space × ℝ → ℝ := fun m q =>
    ρ (q.1 - q.2.1) * C m (q.2.1, q.1 - q.2.2 • q.2.1)
  have hκ (m : Fin 3) : ContDiff ℝ ∞ (κ m) :=
    (hρ.comp (by fun_prop)).mul ((hC m).comp (by fun_prop))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x₀) r, ?_, _, IsSmoothing.sum Finset.univ fun m =>
    IsSmoothing.average hf hf (hκ m) (2 * r) (ContinuousLinearMap.proj m), fun g hg => ?_⟩
  · exact (isOpen_extChartAt_preimage' x₀ isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩
  have hc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : Y → V}
      (hu : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u) :
      ContDiff ℝ ∞ (chartExtend (𝓡 3) x₀ fun y => f y • u y) :=
    (contDiff_chartExtend_family hf (isSmoothFunctionFamily_const (P := ℝ) hu)).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have ha (m : Fin 3) := contMDiff_pi_space.1 (contMDiff_phaseForm he hg) m
  set a : Fin 3 → Space → ℝ := fun m => chartExtend (𝓡 3) x₀ fun y => f y • phaseForm e g y m
  have hT {z : Space} (hz : z ∈ ball (φ x₀) r) : z ∈ φ.target :=
    f.ball_subset ⟨ball_subset_ball f.rIn_lt_rOut.le hz, by simp⟩
  have h1 {z : Space} (hz : z ∈ ball (φ x₀) r) : f =ᶠ[𝓝 (φ.symm z)] 1 :=
    f.eventuallyEq_one_of_dist_lt (extChartAt_source (𝓡 3) x₀ ▸ φ.map_target (hT hz))
      (by rwa [φ.right_inv (hT hz)])
  have hG {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : Y → V) {z : Space}
      (hz : z ∈ ball (φ x₀) r) : chartExtend (𝓡 3) x₀ (fun y => f y • u y) z = u (φ.symm z) := by
    rw [chartExtend_apply x₀ _ (hT hz), (h1 hz).eq_of_nhds, Pi.one_apply, one_smul]
  have hd {z : Space} (hz : z ∈ ball (φ x₀) r) (v : Space) :
      fderiv ℝ (chartExtend (𝓡 3) x₀ fun y => f y • g y) z v = Complex.I *
        (∑ m, C m (v, z) * a m z : ℝ) * chartExtend (𝓡 3) x₀ (fun y => f y • g y) z := by
    have h2 (m : Fin 3) : frameDeriv e m (fun y => f y • g y) (φ.symm z) =
        Complex.I * phaseForm e g (φ.symm z) m * g (φ.symm z) := by
      have h3 : (fun y => f y • g y) =ᶠ[𝓝 (φ.symm z)] g := by
        filter_upwards [h1 hz] with y hy
        rw [hy, Pi.one_apply, one_smul]
      rw [frameDeriv, h3.mfderiv_eq, phaseForm, inv_eq_conj hg]
      exact SeibergWitten.frameDeriv_eq_I_mul_im_mul hg.1 hg.2 m _
    rw [hfC g hg.1, hG g hz, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [chartExtend_apply x₀ _ (hT hz), h2, show a m z = _ from hG _ hz, Complex.real_smul]
    push_cast
    ring
  obtain ⟨c, h⟩ := exists_phase_ball (θ := fun p => ∑ m, C m p * a m p.2)
    (continuous_finsetSum _ fun m _ => (hC m).continuous.mul
      ((hc (ha m)).continuous.comp continuous_snd))
    (fun z _ => (hc hg.1).differentiable (by simp) z)
    (fun z hz => hG g hz ▸ norm_ne_zero_iff.1 (by simp [hg.2]))
    (fun z hz v => hd hz v) hρ.continuous
    (b.tsupport_normed_eq.trans_subset (closedBall_subset_ball (half_lt_self hr)))
    b.integral_normed le_rfl
  refine ⟨c, fun y hy => ?_⟩
  have h2 := h _ hy.2
  rw [hG g hy.2, φ.left_inv hy.1] at h2
  rw [h2]
  congr 4
  have h3 (m : Fin 3) : localAverage x₀ f f (2 * r) (κ m) (fun y => phaseForm e g y m) y =
      ∫ q in segments (2 * r), κ m (φ y, q) * a m (φ y - q.2 • q.1) := by
    rw [localAverage, f.one_of_dist_le (extChartAt_source (𝓡 3) x₀ ▸ hy.1) (mem_ball.1 hy.2).le,
      one_smul]
    rfl
  refine Eq.trans ?_ ((integral_finsetSum _ fun m _ => integrableOn_integrand (hκ m).continuous
    (hc (ha m)).continuous (φ y)).trans (Finset.sum_congr rfl fun m _ => (h3 m).symm))
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [κ, Finset.mul_sum, smul_eq_mul, mul_assoc]
  rfl

variable [CompactSpace Y]

/-- **The phase on a second set** that meets the first one, with the constants of the first. -/
private theorem exists_phase_of_mem_nhds (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {x : Y}
    {N N' : Set Y} (hN : N ∈ 𝓝 x) (hN' : N' ∈ 𝓝 x) {A A' : (Y → Fin 3 → ℝ) → Y → ℝ}
    (hA : IsSmoothing e A) (hA' : IsSmoothing e A') {c c' : (Y → ℂ) → ℂ}
    (h : ∀ g ∈ gaugeGroup Y, ∀ y ∈ N, g y = c g * Complex.exp (A (phaseForm e g) y * Complex.I))
    (h' : ∀ g ∈ gaugeGroup Y, ∀ y ∈ N',
      g y = c' g * Complex.exp (A' (phaseForm e g) y * Complex.I)) :
    ∃ B : (Y → Fin 3 → ℝ) → Y → ℝ, IsSmoothing e B ∧ ∀ g ∈ gaugeGroup Y, ∀ y ∈ N',
      g y = c g * Complex.exp (B (phaseForm e g) y * Complex.I) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have := ChartedSpace.locallyConnectedSpace Space Y
  obtain ⟨S, hSN, hSo, hxS, hS⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this x _
    (Filter.inter_mem hN hN')
  obtain ⟨f, hfS⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 3)
    (hSo.mem_nhds hxS)).ex_mem
  set m := ∫ y, f y ∂frameVolume e
  have hm : 0 < m := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    f.hasCompactSupport (fun _ => f.nonneg) (f.eq_one.trans_ne one_ne_zero)
  -- the difference of the phases and its mean
  have hD := hA'.add (hA.const_mul (-1))
  obtain ⟨D, hDs, hDf⟩ := hD.exists_transpose_pi he
  have hDc (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (D k f) := (hDs k).contMDiff he f.contMDiff
  refine ⟨_, hA'.add (IsSmoothing.sum Finset.univ fun k => IsSmoothing.mean
    (contMDiff_const (c := -m⁻¹)) (hDc k) (ContinuousLinearMap.proj k)), fun g hg y hy => ?_⟩
  set a := phaseForm e g
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := contMDiff_phaseForm he hg
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2])
  have hc0 : c g ≠ 0 := left_ne_zero_of_mul (h g hg x (mem_of_mem_nhds hN) ▸ hg0)
  have hc0' : c' g ≠ 0 := left_ne_zero_of_mul (h' g hg x (mem_of_mem_nhds hN') ▸ hg0)
  have hexp (z : Y) (hz : z ∈ S) :
      Complex.exp ((A' a z + -1 * A a z : ℝ) * Complex.I) = c g / c' g := by
    have h1 := (h g hg z (hSN hz).1).symm.trans (h' g hg z (hSN hz).2)
    rw [neg_one_mul, ← sub_eq_add_neg, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      div_eq_div_iff (Complex.exp_ne_zero _) hc0']
    linear_combination -h1
  have hconst (z : Y) (hz : z ∈ S) : A' a z + -1 * A a z = A' a x + -1 * A a x :=
    eq_of_exp_eq hS.isPreconnected (hD.contMDiff he ha).continuous.continuousOn hexp hz hxS
  have hmean : ∑ k, -m⁻¹ * ∫ z, D k f z * a z k ∂frameVolume e = -(A' a x + -1 * A a x) := by
    have h1 (k : Fin 3) : Integrable (fun z => D k f z * a z k) (frameVolume e) :=
      Continuous.integrable_of_hasCompactSupport
        ((hDc k).continuous.mul (contMDiff_pi_space.1 ha k).continuous)
        (HasCompactSupport.of_compactSpace _)
    have h2 : ∫ z, (A' a z + -1 * A a z) * f z ∂frameVolume e = (A' a x + -1 * A a x) * m := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ S
      · simp only [hconst z hz]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hz (hfS h)]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => h1 k, ← mul_right_inj' hm.ne',
      ← mul_assoc, mul_neg, mul_inv_cancel₀ hm.ne', neg_one_mul, mul_neg, mul_comm m, ← h2,
      hDf a f ha f.contMDiff]
    simp only [mul_comm]
  have h1 : A' a y + ∑ k, -m⁻¹ * ∫ z, D k f z * a z k ∂frameVolume e =
    A' a y - (A' a x + -1 * A a x) := by rw [hmean, sub_eq_add_neg]
  refine Eq.trans ?_ (congrArg (fun t : ℝ => c g * Complex.exp (t * Complex.I)) h1.symm)
  have h2 : g y = c' g * Complex.exp (A' a y * Complex.I) := h' g hg y hy
  simp only [h2, Complex.ofReal_sub (A' a y), sub_mul, Complex.exp_sub, hexp x hxS]
  field_simp

/-- **Phases of gauge transformations**: on the sets of a finite cover they are `exp (i A a)` for
the one-form `a = g⁻¹ dg / i`, with smoothing operators `A`, up to one constant. -/
theorem exists_phases [ConnectedSpace Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) :
    ∃ (n : ℕ) (ζ : Fin n → Y → ℝ) (A : Fin n → (Y → Fin 3 → ℝ) → Y → ℝ),
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (ζ k)) ∧ (∀ k, IsSmoothing e (A k)) ∧ (∀ y, ∃ k, ζ k y ≠ 0) ∧
      ∀ g ∈ gaugeGroup Y, ∃ c : ℂ, ∀ k y, ζ k y ≠ 0 → g y =
        c * Complex.exp (A k (fun x i => ((g x)⁻¹ * frameDeriv e i g x).im) y * Complex.I) := by
  obtain ⟨x₁⟩ : Nonempty Y := inferInstance
  choose N hN A hA h using exists_local_phase he
  choose! c hc using h
  -- the points near which the constants are those of the first point
  set S : Set Y := {y | ∃ M ∈ 𝓝 y, ∃ B, IsSmoothing e B ∧ ∀ g ∈ gaugeGroup Y, ∀ x ∈ M,
    g x = c x₁ g * Complex.exp (B (phaseForm e g) x * Complex.I)}
  have hS : S = univ := by
    refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun y hy => ?_,
      isOpen_iff_mem_nhds.2 fun y ⟨M, hM, h⟩ => ?_⟩ ⟨x₁, N x₁, hN x₁, A x₁, hA x₁, hc x₁⟩
    · obtain ⟨x, hx, M, hM, B, hB, h⟩ := mem_closure_iff_nhds.1 hy _
        (eventually_mem_nhds_iff.2 (hN y))
      exact ⟨N y, hN y, exists_phase_of_mem_nhds he hM hx hB (hA y) h (hc y)⟩
    · filter_upwards [eventually_mem_nhds_iff.2 hM] with x hx using ⟨M, hx, h⟩
  choose M hM B hB h using fun y => (hS ▸ mem_univ y : y ∈ S)
  choose f hf using fun y => (SmoothBumpFunction.nhds_basis_support (I := 𝓡 3) (hM y)).ex_mem
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => Function.support (f y))
    fun y _ => (f y).support_mem_nhds
  refine ⟨t.card, fun k => f (t.equivFin.symm k), fun k => B (t.equivFin.symm k),
    fun k => (f _).contMDiff, fun k => hB _, fun y => ?_, fun g hg => ⟨c x₁ g, fun k y hy =>
      h _ g hg y (hf _ (subset_tsupport _ hy))⟩⟩
  obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  refine ⟨t.equivFin ⟨z, hz⟩, ?_⟩
  beta_reduce
  rwa [t.equivFin.symm_apply_apply]

end FurtherProofs.MonopoleKnot
