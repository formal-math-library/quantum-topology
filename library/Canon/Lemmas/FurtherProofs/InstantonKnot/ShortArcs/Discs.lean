/-
Connections with little energy on a family of discs in a four-manifold.
-/
import Canon.Lemmas.Gauge.RadialGauge.Bounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Circle
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Near

/-!
# Discs with little energy

A connection with little energy on a family of discs in a four-manifold has a holonomy close to 1
around the boundary of one of them.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsDiscFamily.exists_norm_transport_sub_one_sq_le`
-/

open scoped Manifold ContDiff Quaternion Real NNReal ENNReal Topology
open Set Metric Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP PropertyP.Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {k : T.Index}

/-- The coefficients of a tangent vector in the frame of a gauge. -/
private theorem coeff_gaugeFrame (x : T.piece k) (v : TangentSpace I (x : M)) (i : Fin 4) :
    (T.isLocalFrameOn_gaugeFrame k).coeff i x v = (T.isLocalFrameOn k).coeff i (x : M) v :=
  (congrArg ((T.isLocalFrameOn_gaugeFrame k).coeff i x)
    ((T.isLocalFrameOn k).coeff_sum_eq (fun _ => (v : E)) x.2)).trans
      ((T.isLocalFrameOn_gaugeFrame k).coeff_sum_smul (mem_univ x) _ i)

private theorem norm_sum_sum_smul_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : Fin 4 → ℝ) (Φ : Fin 4 → Fin 4 → V) : ‖∑ i, ∑ j, (a i * b j) • Φ i j‖ ^ 2 ≤
      (∑ i, ∑ j, (a i * b j) ^ 2) * ∑ i, ∑ j, ‖Φ i j‖ ^ 2 := by
  simp only [← Fintype.sum_prod_type']
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp only [sq_abs]

variable [BoundarylessManifold I M]

/-- **A connection on a family of discs** in coordinates. -/
private theorem exists_isConnectionOn {q : ℂ × ℂ → M} (hq : T.IsDiscFamily k q) (v w : ℂ × ℂ) :
    ∃ c : ℝ≥0, ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]),
      F.IsConnection A → ∃ α : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℍ[ℝ], IsConnectionOn α univ ∧
        ∀ x ∈ closedBall 0 1, (∀ u, α x u = ∑ i, T.coeff i (q x) (mfderiv 𝓘(ℝ, ℂ × ℂ) I q x u) •
          (F.potential k i (q x) + F.turn k (q x) (A (q x) i))) ∧
            ‖formCurvature α x v w‖ ^ 2 ≤ c * F.energyDensity A (q x) := by
  classical
  set he := T.isLocalFrameOn_gaugeFrame k
  set W : Set (ℂ × ℂ) := q ⁻¹' T.source k
  have hW : IsOpen W := (T.isOpen_source k).preimage hq.contMDiff.continuous
  have hK := isCompact_closedBall (0 : ℂ × ℂ) 1
  let p (x : ℂ × ℂ) : T.piece k :=
    if h : q x ∈ T.piece k then ⟨q x, h⟩ else ⟨q 0, hq.mapsTo (mem_closedBall_self zero_le_one)⟩
  have hp {x} (hx : x ∈ W) : (p x : M) = q x := congrArg Subtype.val (dif_pos hx)
  have hpq {x} (hx : x ∈ W) : Subtype.val ∘ p =ᶠ[𝓝 x] q := by
    filter_upwards [hW.mem_nhds hx] with y hy using hp hy
  have hpW {x} (hx : x ∈ W) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) I ∞ p x :=
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ((hq.contMDiff x).congr_of_eventuallyEq (hpq hx))
  have hpo : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) I ∞ p W := fun x hx => (hpW hx).contMDiffWithinAt
  -- the coefficients of the derivative
  have hc {x} (hx : x ∈ W) (u : ℂ × ℂ) (i : Fin 4) :
      he.coeff i (p x) (mfderiv 𝓘(ℝ, ℂ × ℂ) I p x u) =
        (T.isLocalFrameOn k).coeff i (q x) (mfderiv 𝓘(ℝ, ℂ × ℂ) I q x u) := by
    have h := mfderiv_comp (I' := I) x ((contMDiff_subtype_val (n := 1)
      (U := T.piece k)).mdifferentiableAt one_ne_zero) ((hpW hx).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val, (hpq hx).mfderiv_eq] at h
    have h' (y : M) (hy : y = q x) (z : E) :
        (T.isLocalFrameOn k).coeff i y z = (T.isLocalFrameOn k).coeff i (q x) z := by rw [hy]
    exact (coeff_gaugeFrame (p x) _ i).trans ((h' _ (hp hx) _).trans (congrArg
      (fun L : ℂ × ℂ →L[ℝ] E => (T.isLocalFrameOn k).coeff i (q x) (L u)) h).symm)
  have ha (u : ℂ × ℂ) (i : Fin 4) : ContinuousOn (fun x =>
      he.coeff i (p x) (mfderiv 𝓘(ℝ, ℂ × ℂ) I p x u)) W := by
    have h := (contDiffOn_formPullback (he := he) hW hpo (A := fun j _ => if j = i then 1 else 0)
      fun _ => contMDiff_const).continuousOn.clm_apply (continuousOn_const (c := u))
    simpa [formPullback_apply, Function.comp_def] using
      Quaternion.continuous_re.comp_continuousOn h
  obtain ⟨c, hc'⟩ := hK.exists_bound_of_continuousOn (ContinuousOn.mono (s := W) (f := fun x =>
    ∑ i, ∑ j, (he.coeff i (p x) (mfderiv 𝓘(ℝ, ℂ × ℂ) I p x v) *
      he.coeff j (p x) (mfderiv 𝓘(ℝ, ℂ × ℂ) I p x w)) ^ 2) (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => ((ha v i).mul (ha w j)).pow 2) hq.mapsTo)
  -- the connection is cut off outside of a neighbourhood of the discs
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hq.mapsTo
  rw [cthickening_closedBall hδ.le zero_le_one] at hδW
  let χ : ContDiffBump (0 : ℂ × ℂ) := ⟨δ / 2 + 1, δ + 1, by positivity, by linarith⟩
  refine ⟨c.toNNReal * 2, fun F A hA => ?_⟩
  have hB := QuaternionBundle.isConnection_iff.1 hA k
  set b := formPullback he p (F.localForm k A)
  have hb : ContDiffOn ℝ ∞ b W := contDiffOn_formPullback hW hpo fun i => (hB i).1
  have hχ {x : ℂ × ℂ} (hx : x ∈ closedBall 0 1) : (fun y => χ y • b y) =ᶠ[𝓝 x] b :=
    Gauge.RadialGauge.bump_smul_eventuallyEq χ b
      (closedBall_subset_ball (show 1 < δ / 2 + 1 by linarith) hx)
  refine ⟨fun y => χ y • b y, ⟨contDiffOn_univ.2
    (Gauge.RadialGauge.contDiff_bump_smul χ hW hδW hb), fun x u _ => ?_⟩,
      fun x hx => ⟨fun u => ?_, ?_⟩⟩
  · have h : (b x u).re = 0 := re_formPullback (fun i => (hB i).2.1) u
    simp [h]
  · refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℍ[ℝ] => L u) (hχ hx).eq_of_nhds).trans
      (Eq.trans ?_ (T.sum_coeff_smul_eq (hq.mapsTo hx) _ _).symm)
    refine (formPullback_apply u).trans (Finset.sum_congr rfl fun i _ =>
      congrArg₂ (α := ℝ) (β := ℍ[ℝ]) (· • ·) (hc (hq.mapsTo hx) u i) ?_)
    rw [QuaternionBundle.localForm, hp (hq.mapsTo hx)]
  · have h : formCurvature (fun y => χ y • b y) x v w = formCurvature b x v w := by
      simp only [formCurvature, (hχ hx).fderiv_eq, (hχ hx).eq_of_nhds]
    rw [h, curvature_formPullback hW hpo (fun i => (hB i).1) (hq.mapsTo hx)]
    refine (norm_sum_sum_smul_sq_le _ _ _).trans ((mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hc' x hx).trans c.le_coe_toNNReal)) (by positivity)).trans_eq ?_)
    rw [← PropertyP.two_mul_energyDensity, QuaternionBundle.energyDensity_localForm
      (hA.1.isDiffAt _), hp (hq.mapsTo hx), ← mul_assoc]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Integrals along an immersed compact set. -/
private theorem exists_setLIntegral_comp_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasureSpace P] [BorelSpace P]
    [(volume : Measure P).IsAddHaarMeasure] (T : MetricFrame I M 4) {q : P → M}
    (hq : ContMDiff 𝓘(ℝ, P) I ∞ q) (hd : finrank ℝ P = finrank ℝ E) {K : Set P} (hK : IsCompact K)
    (hKq : ∀ p ∈ K, Function.Injective (mfderiv 𝓘(ℝ, P) I q p)) :
    ∃ C : ℝ≥0, ∀ f : M → ℝ≥0∞, Measurable f →
      ∫⁻ p in K, f (q p) ≤ C * ∫⁻ x in q '' K, f x ∂T.volume := by
  obtain ⟨C, -, hC⟩ := exists_map_restrict_le T hq hd hK hKq
  have hS : MeasurableSet (q '' K) := (hK.image hq.continuous).measurableSet
  refine ⟨C, fun f hf => ?_⟩
  calc ∫⁻ p in K, f (q p) = ∫⁻ p in K, (q '' K).indicator f (q p) :=
        setLIntegral_congr_fun hK.measurableSet fun p hp =>
          (indicator_of_mem (mem_image_of_mem q hp) f).symm
    _ = ∫⁻ x, (q '' K).indicator f x ∂(volume.restrict K).map q :=
        (lintegral_map (hf.indicator hS) hq.continuous.measurable).symm
    _ ≤ ∫⁻ x, (q '' K).indicator f x ∂((C : ℝ≥0∞) • T.volume) := lintegral_mono' hC le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_indicator hS, smul_eq_mul]

/-- **Discs with little curvature.**  If a connection has little energy on a family of discs, then
its holonomy around one of the circles is close to 1. -/
theorem MetricFrame.IsDiscFamily.exists_norm_transport_sub_one_sq_le {k : T.Index} {q : ℂ × ℂ → M}
    (hq : T.IsDiscFamily k q) (hE : finrank ℝ E = 4) : ∃ C : ℝ≥0, ∀ (F : QuaternionBundle T)
      (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]), F.IsConnection A → ∃ w ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal (‖PropertyP.transport (F.alongCurve k A (rim q w)) 1 - 1‖ ^ 2) ≤
          C * ∫⁻ x in q '' closedBall 0 1, ENNReal.ofReal (F.energyDensity A x) ∂T.volume := by
  have : (MeasureTheory.volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod _ _).IsAddHaarMeasure
  obtain ⟨C, hC⟩ := exists_setLIntegral_comp_le T hq.contMDiff (by simp [hE])
    (isCompact_closedBall (0 : ℂ × ℂ) 1) fun p hp => hq.injective hp
  obtain ⟨c, hc⟩ := exists_isConnectionOn hq (1, 0) (Complex.I, 0)
  refine ⟨c * C, fun F A hA => ?_⟩
  obtain ⟨α, hα, hα'⟩ := hc F A hA
  obtain ⟨w, hw, h⟩ := exists_norm_transport_circleMap_sub_one_sq_le hα
  refine ⟨w, hw, ?_⟩
  have h2 : F.alongCurve k A (rim q w) = fun t => α (circleMap 0 1 (2 * π * t), w)
      (2 * π * (circleMap 0 1 (2 * π * t) * Complex.I), 0) := funext fun t => by
    have h3 : HasDerivAt (fun t => (circleMap 0 1 (2 * π * t), w))
        (2 * π * (circleMap 0 1 (2 * π * t) * Complex.I), 0) t := by
      simpa using ((hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t
        ((hasDerivAt_id t).const_mul (2 * π))).prodMk (hasDerivAt_const t w)
    have h4 := ((hq.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      h3.hasFDerivAt.hasMFDerivAt).mfderiv
    rw [(hα' _ (by simpa [Prod.norm_def] using hw)).1]
    refine Finset.sum_congr rfl fun i _ => congrArg (T.coeff i (rim q w t) · • _)
      ((congrArg (fun L : ℝ →L[ℝ] E => L 1) h4).trans ?_)
    exact congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) I q _) (one_smul ℝ _)
  rw [h2]
  calc _ ≤ ENNReal.ofReal (∫ p in closedBall (0 : ℂ × ℂ) 1,
          ‖formCurvature α p (1, 0) (Complex.I, 0)‖ ^ 2) := ENNReal.ofReal_le_ofReal h
    _ ≤ ∫⁻ p in closedBall (0 : ℂ × ℂ) 1, ENNReal.ofReal
          (‖formCurvature α p (1, 0) (Complex.I, 0)‖ ^ 2) := by
        refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans_eq ?_)
        simp only [Real.enorm_of_nonneg (sq_nonneg _)]
    _ ≤ ∫⁻ p in closedBall (0 : ℂ × ℂ) 1, c * ENNReal.ofReal (F.energyDensity A (q p)) := by
        refine setLIntegral_mono' isClosed_closedBall.measurableSet fun p hp => ?_
        refine (ENNReal.ofReal_le_ofReal (hα' p hp).2).trans_eq ?_
        rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul, mul_assoc]
        gcongr
        exact hC _ (QuaternionBundle.continuous_energyDensity hA).measurable.ennreal_ofReal

end FurtherProofs.InstantonKnot
