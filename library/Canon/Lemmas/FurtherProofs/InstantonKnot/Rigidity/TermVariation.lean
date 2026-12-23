/-
The variation of the term of the parallel circles.
-/
import Canon.Lemmas.Analysis.ShortArc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.RotationAxis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubePotential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeVolume

/-!
# The variation of the term of the parallel circles

A section which nearly carries a connection to another one also nearly carries the axis of the
holonomy around each circle of a flat tube to that of the other connection.  So it nearly carries
the term of the circles to that of the other connection, and the square of the error is at most the
integral of the fourth power of the defect, times the scale of the tube.

## Main results

* `FurtherProofs.InstantonKnot.norm_rotationAxis_mul_sub_le`: the axes of two rotations.
* `FurtherProofs.InstantonKnot.lintegral_periodic_prod`: averages over the periods.
* `FurtherProofs.InstantonKnot.FlatTube.exists_integral_circleTerm_le`: the estimate.
-/

open scoped Manifold ContDiff Quaternion Laplacian ENNReal
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The integral of a periodic function over a period. -/
theorem lintegral_periodic_add {ℓ : ℝ} (hℓ : 0 < ℓ) {g : ℝ → ℝ≥0∞} (hg : Periodic g ℓ) (t : ℝ) :
    ∫⁻ s in Icc 0 ℓ, g (t + s) = ∫⁻ s in Ico 0 ℓ, g s := by
  have h1 := (isAddFundamentalDomain_Ioc hℓ t).setLIntegral_eq (isAddFundamentalDomain_Ioc hℓ 0)
    g hg.map_vadd_zmultiples
  have h2 := (measurePreserving_add_left volume t).setLIntegral_comp_emb
    (measurableEmbedding_addLeft t) g (Ioc 0 ℓ)
  rw [zero_add] at h1
  rw [image_const_add_Ioc, add_zero] at h2
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, setLIntegral_congr Ico_ae_eq_Ioc, ← h1, h2]

/-- The averages of a function which is periodic in the first variable. -/
theorem lintegral_periodic_prod {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {ℓ : ℝ} (hℓ : 0 < ℓ) {φ : ℝ × α → ℝ≥0∞} (hφ : Measurable φ) {S : Set α} (hS : MeasurableSet S)
    (hp : ∀ y ∈ S, Periodic (fun t => φ (t, y)) ℓ) :
    ∫⁻ v in Ico 0 ℓ ×ˢ S, (∫⁻ s in Icc 0 ℓ, φ (v.1 + s, v.2)) ∂(volume.prod μ) =
      ENNReal.ofReal ℓ * ∫⁻ v in Ico 0 ℓ ×ˢ S, φ v ∂(volume.prod μ) := by
  have h0 : Measurable fun y => ∫⁻ s in Ico 0 ℓ, φ (s, y) := hφ.lintegral_prod_left'
  have h1 : ∫⁻ v in Ico 0 ℓ ×ˢ S, (∫⁻ s in Icc 0 ℓ, φ (v.1 + s, v.2)) ∂(volume.prod μ) =
      ∫⁻ v in Ico 0 ℓ ×ˢ S, (∫⁻ s in Ico 0 ℓ, φ (s, v.2)) ∂(volume.prod μ) :=
    setLIntegral_congr_fun (measurableSet_Ico.prod hS) fun v hv =>
      lintegral_periodic_add hℓ (hp v.2 hv.2) v.1
  have h2 : Measurable fun v : ℝ × α => ∫⁻ s in Ico 0 ℓ, φ (s, v.2) := h0.comp measurable_snd
  rw [h1, ← Measure.prod_restrict, lintegral_prod_symm _ h2.aemeasurable,
    lintegral_prod_symm _ hφ.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  rw [lintegral_mul_const _ h0, mul_comm]

/-- **The axes of two rotations** which a quaternion nearly carries to each other. -/
theorem norm_rotationAxis_mul_sub_le {r : ℝ} {h h' q : ℍ[ℝ]} (hh : ‖h‖ = 1) (hh' : ‖h'‖ = 1)
    (hr : 0 < r) (hr' : r ≤ ‖h'.im‖) :
    ‖rotationAxis r h * q - q * rotationAxis r h'‖ ≤ 2 * ‖q * h' - h * q‖ / ‖h'.im‖ := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  obtain ⟨p, hp, t, ht, rfl⟩ : ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t • p = q :=
    ⟨‖q‖⁻¹ • q, by simp [norm_smul, hq], ‖q‖, norm_nonneg q, by simp [smul_smul, hq]⟩
  have h1 : p * star p = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]
    simp
  have h2 : star p * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]
    simp
  have hp' : ‖star p‖ = 1 := by rw [Quaternion.norm_star, hp]
  have h3 := rotationAxis_conj (h := h) r hp'
  rw [star_star] at h3
  have h4 : rotationAxis r h * p - p * rotationAxis r h' =
      p * (rotationAxis r (star p * h * p) - rotationAxis r h') := by
    rw [h3, mul_sub, ← mul_assoc, ← mul_assoc, h1, one_mul]
  have h5 := norm_rotationAxis_sub_le (h := star p * h * p) (by simp [hp, hh]) hh' hr hr'
  have h6 : ‖star p * h * p - h'‖ = ‖p * h' - h * p‖ := by
    have : star p * h * p - h' = star p * -(p * h' - h * p) := by
      rw [neg_sub, mul_sub, ← mul_assoc, ← mul_assoc, h2, one_mul]
    rw [this, norm_mul, norm_neg, hp', one_mul]
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h4, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    norm_smul, norm_smul, norm_mul, hp, one_mul, ← h6, mul_left_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h5 (norm_nonneg t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R : ℝ}

/-- The integral of a function over the circles of a shell. -/
theorem FlatTube.lintegral_circle (U : FlatTube T ℓ c σ ρ) (hℓ : 0 < ℓ) (hσ : σ < R / 2)
    (hR : R < ρ) {d : M → ℝ} (hd : Continuous d) :
    ∫⁻ v in Ico 0 ℓ ×ˢ {y : EuclideanSpace ℝ (Fin 3) | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R},
        (∫⁻ s in Icc 0 ℓ, ENNReal.ofReal (d (U.map (v.1 + s, v.2)))) = ENNReal.ofReal ℓ *
      ∫⁻ v in Ico 0 ℓ ×ˢ {y : EuclideanSpace ℝ (Fin 3) | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R},
        ENNReal.ofReal (d (U.map v)) := by
  have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin 3) | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  let φ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    (tubeDomain σ ρ).indicator fun v => ENNReal.ofReal (d (U.map v))
  have hφ : Measurable φ := by
    classical
    have h : φ = (tubeDomain σ ρ).piecewise (fun v => ENNReal.ofReal (d (U.map v))) 0 :=
      piecewise_eq_indicator.symm
    rw [h]
    exact ContinuousOn.measurable_piecewise ((ENNReal.continuous_ofReal.comp hd).comp_continuousOn
      U.contMDiffOn_map.continuousOn) continuousOn_const (isOpen_tubeDomain σ ρ).measurableSet
  have h1 {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R) :
      φ v = ENNReal.ofReal (d (U.map v)) :=
    indicator_of_mem (show v ∈ tubeDomain σ ρ from ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩) _
  have h2 := lintegral_periodic_prod (μ := volume) hℓ hφ hS fun y hy t => by
    have hv : (t, y) ∈ tubeDomain σ ρ := ⟨hσ.trans_le hy.1, hy.2.trans_lt hR⟩
    have h := U.map_add_period hv 1
    rw [Int.cast_one, one_mul] at h
    exact (h1 (v := (t + ℓ, y)) hy).trans ((congrArg (fun x => ENNReal.ofReal (d x)) h).trans
      (h1 (v := (t, y)) hy).symm)
  refine Eq.trans (setLIntegral_congr_fun (measurableSet_Ico.prod hS) fun v hv => ?_)
    (h2.trans (congrArg _ (setLIntegral_congr_fun (measurableSet_Ico.prod hS) fun v hv =>
      h1 hv.2)))
  exact lintegral_congr fun s => (h1 (v := (v.1 + s, v.2)) hv.2).symm

variable [CompleteSpace E]

/-- Commutators with values of the deformation operator, in a gauge. -/
theorem QuaternionBundle.sum_norm_sq_values (F : QuaternionBundle T) (k : T.Index) (x : M)
    (a b : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (q : ℍ[ℝ]) :
    ∑ i, ‖F.values.turn k x a i * F.turn k x q - F.turn k x q * F.values.turn k x b i‖ ^ 2 =
      ∑ i, ‖a i * q - q * b i‖ ^ 2 := by
  have h1 := (F.values.turn k x).norm_map (WithLp.toLp 2 fun i => a i * q - q * b i)
  have h2 (i : Fin 4) : F.values.turn k x (WithLp.toLp 2 fun i => a i * q - q * b i) i =
      F.values.turn k x a i * F.turn k x q - F.turn k x q * F.values.turn k x b i := by
    simp only [MetricBundle.values_turn_apply, map_sub, F.turn_mul, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have h3 := congrArg (· ^ 2) h1
  simp only [PiLp.norm_sq_eq_of_L2, h2] at h3
  exact h3

namespace FlatTube

variable [FiniteDimensional ℝ E]

/-- The variation of the term at a point. -/
theorem sum_norm_sq_circleTerm_le (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
    {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {f : M → ℍ[ℝ]} {r μ C : ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hc : 0 ≤ c) (hℓ : 0 < ℓ) (hr : 0 < r) (hrμ : r ≤ μ)
    (hC : |Δ (tubePotential R) v.2| ≤ C) (hv : v ∈ tubeDomain σ ρ)
    (hvR : R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hf : F.IsSmooth f) (hμ : μ ≤ ‖(U.holonomy F B (U.map v)).im‖) :
    ∑ i, ‖U.circleTerm F R r A (U.map v) i * f (U.map v) -
        f (U.map v) * U.circleTerm F R r B (U.map v) i‖ ^ 2 ≤
      (2 * C * c / μ * ∫ s in (0 : ℝ)..ℓ, ‖F.defect A B f (U.map (v.1 + s, v.2))‖) ^ 2 := by
  have h1 := U.norm_read_mul_holonomy_sub_le hc hℓ.le hv hA hB hf
  have h2 := norm_rotationAxis_mul_sub_le (q := F.read U.gauge f (U.map v)) (U.norm_holonomy hv hA)
    (U.norm_holonomy hv hB) hr (hrμ.trans hμ)
  have h3 (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
      F.values.turn U.gauge (U.map v) (U.circleTerm F R r A (U.map v)) = WithLp.toLp 2
        (Pi.single 1 (-(Δ (tubePotential R) v.2) • rotationAxis r (U.holonomy F A (U.map v)))) := by
    rw [circleTerm, MetricBundle.ofGauge,
      indicator_of_mem (show U.map v ∈ U.shell R from ⟨v, hvR, rfl⟩),
      LinearIsometryEquiv.apply_symm_apply, U.coord_map_snd hv]
  have hμ0 : 0 < μ := hr.trans_le hrμ
  rw [← F.sum_norm_sq_values U.gauge, h3, h3,
    Finset.sum_eq_single 1 (fun i _ hi => by simp [hi]) (by simp)]
  simp only [Pi.single_eq_same, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_smul, norm_neg, Real.norm_eq_abs]
  refine (mul_le_mul hC (h2.trans (div_le_div₀ (mul_nonneg two_pos.le (mul_nonneg hc
    (intervalIntegral.integral_nonneg hℓ.le fun _ _ => norm_nonneg _)))
    (mul_le_mul_of_nonneg_left h1 two_pos.le) hμ0 hμ)) (norm_nonneg _)
    ((abs_nonneg _).trans hC)).trans_eq ?_
  ring

/-- **The variation of the term of the parallel circles.** -/
theorem exists_integral_circleTerm_le [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M] (hℓ : 0 < ℓ) : ∃ C : ℝ,
    ∀ {T : MetricFrame I M 4} {c σ ρ R r μ : ℝ} (U : FlatTube T ℓ c σ ρ) (F : QuaternionBundle T),
      0 < c → 0 < R → σ < R / 2 → R < ρ → 0 < r → r ≤ μ →
      ∀ A B, F.IsConnection A → F.IsConnection B →
      (∀ x ∈ U.shell R, μ ≤ ‖(U.holonomy F B x).im‖) → ∀ f, F.IsSmooth f →
        ∫ x, ∑ i : Fin 4, ‖U.circleTerm F R r A x i * f x - f x * U.circleTerm F R r B x i‖ ^ 2
          ∂T.volume ≤
            C * (c ^ 2 / μ) ^ 2 * √(R ^ 3) * √(∫ x, ‖F.defect A B f x‖ ^ 4 ∂T.volume) := by
  obtain ⟨C₀, hC₀⟩ := exists_tubePotential_le
  set V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal with hV
  refine ⟨4 * C₀ ^ 2 * ℓ ^ 2 * √(ℓ * V),
    fun {T c σ ρ R r μ} U F hc hR0 hσ hR hr hrμ A B hA hB hμ f hf => ?_⟩
  set G : M → ℝ := fun x =>
    ∑ i : Fin 4, ‖U.circleTerm F R r A x i * f x - f x * U.circleTerm F R r B x i‖ ^ 2 with hG
  set d : M → ℝ := fun x => ‖F.defect A B f x‖ with hd
  have hdc : Continuous d := (F.isSmooth_defect hA.1 hB.1 hf).continuous_norm
  have hG0 (x) (hx : x ∉ U.shell R) : G x = 0 := by
    have h (A) : U.circleTerm F R r A x = 0 := by
      rw [circleTerm, MetricBundle.ofGauge, indicator_of_notMem hx]
    simp [hG, h]
  have hS : MeasurableSet (U.shell R) := (U.isCompact_shell hℓ hσ hR).measurableSet
  set S := {y : EuclideanSpace ℝ (Fin 3) | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R}
  have hshell (g : M → ℝ≥0∞) : ∫⁻ x in U.shell R, g x ∂T.volume =
      ENNReal.ofReal (c ^ 4) * ∫⁻ v in Ico 0 ℓ ×ˢ S, g (U.map v) :=
    U.setLIntegral_shell hℓ hc hσ hR g
  set K := 2 * C₀ * c / μ with hK
  -- the term at a point
  have h1 (v) (hv : v ∈ Ico 0 ℓ ×ˢ S) : ENNReal.ofReal (G (U.map v)) ≤ ENNReal.ofReal (K ^ 2 * ℓ) *
      ∫⁻ s in Icc 0 ℓ, ENNReal.ofReal (d (U.map (v.1 + s, v.2)) ^ 2) := by
    have hv' : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv.2.1, hv.2.2.trans_lt hR⟩
    have h := U.sum_norm_sq_circleTerm_le hc.le hℓ hr hrμ (hC₀ R hR0 v.2).2 hv' hv.2 hA hB hf
      (hμ _ ⟨v, hv.2, rfl⟩)
    have hdv : Continuous fun s => d (U.map (v.1 + s, v.2)) :=
      hdc.comp (U.contMDiff_circle hv').continuous
    have h0 := Analysis.ShortArc.sq_lintegral_le (volume.restrict (Icc 0 ℓ))
      hdv.measurable.ennreal_ofReal.aemeasurable
    rw [← ofReal_integral_eq_lintegral_ofReal hdv.continuousOn.integrableOn_Icc
      (ae_of_all _ fun _ => norm_nonneg _), Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hℓ.le] at h0
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _),
      mul_assoc (ENNReal.ofReal (K ^ 2))]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.ofReal_pow (intervalIntegral.integral_nonneg hℓ.le fun _ _ => norm_nonneg _)]
    refine h0.trans_eq (congrArg _ (lintegral_congr fun s => ?_))
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
  -- the integral of the term
  have h2 : ∫⁻ x, ENNReal.ofReal (G x) ∂T.volume ≤
      ENNReal.ofReal (K ^ 2 * ℓ ^ 2) * ∫⁻ x in U.shell R, ENNReal.ofReal (d x ^ 2) ∂T.volume := by
    have h3 : ∫⁻ x, ENNReal.ofReal (G x) ∂T.volume =
        ∫⁻ x in U.shell R, ENNReal.ofReal (G x) ∂T.volume := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ U.shell R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hG0 x hx, ENNReal.ofReal_zero]
    rw [h3, hshell, hshell, mul_left_comm]
    refine mul_le_mul' le_rfl ((setLIntegral_mono' (measurableSet_Ico.prod ?_) h1).trans_eq ?_)
    · exact ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).measurableSet
    · rw [lintegral_const_mul', U.lintegral_circle hℓ hσ hR (d := fun x => d x ^ 2) (hdc.pow 2),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← sq]
      exact ENNReal.ofReal_ne_top
  -- the integral of the defect
  have h3 : (∫⁻ x in U.shell R, ENNReal.ofReal (d x ^ 2) ∂T.volume) ^ 2 ≤
      ENNReal.ofReal (c ^ 4 * (ℓ * (R ^ 3 * V))) * ENNReal.ofReal (∫ x, d x ^ 4 ∂T.volume) := by
    refine (Analysis.ShortArc.sq_lintegral_le (T.volume.restrict (U.shell R))
      (hdc.pow 2).measurable.ennreal_ofReal.aemeasurable).trans (mul_le_mul' ?_ ?_)
    · rw [Measure.restrict_apply_univ, ← setLIntegral_one, hshell, setLIntegral_one,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hℓ.le]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      refine (measure_mono (t := Metric.closedBall 0 R) fun y hy => by simpa using hy.2).trans_eq ?_
      rw [Measure.addHaar_closedBall _ _ hR0.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (by positivity), hV, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    · rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => d x ^ 4)
        ((hdc.pow 4).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun _ => by positivity)]
      refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun x => ?_)
      rw [Pi.pow_apply, ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  have hX : 0 ≤ ∫ x, d x ^ 4 ∂T.volume := integral_nonneg fun x => by positivity
  set X := ∫ x, d x ^ 4 ∂T.volume
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hY : (4 * C₀ ^ 2 * ℓ ^ 2 * √(ℓ * V) * (c ^ 2 / μ) ^ 2 * √(R ^ 3) * √X) ^ 2 =
      (K ^ 2 * ℓ ^ 2) ^ 2 * (c ^ 4 * (ℓ * (R ^ 3 * V)) * X) := by
    simp only [mul_pow, Real.sq_sqrt hX, Real.sq_sqrt (mul_nonneg hℓ.le hV0),
      Real.sq_sqrt (pow_nonneg hR0.le 3), hK]
    ring
  have hG1 (x) : ‖G x‖ = G x := Real.norm_of_nonneg (by positivity)
  refine (le_abs_self _).trans ((norm_integral_le_lintegral_norm G).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_))
  simp only [hG1]
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (by positivity), hY]
  refine (pow_le_pow_left' h2 2).trans ?_
  rw [mul_pow, ENNReal.ofReal_mul (p := (K ^ 2 * ℓ ^ 2) ^ 2) (by positivity),
    ENNReal.ofReal_pow (p := K ^ 2 * ℓ ^ 2) (by positivity)]
  refine mul_le_mul' le_rfl (h3.trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]

end FlatTube

end FurtherProofs.InstantonKnot
