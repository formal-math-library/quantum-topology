/-
Gauge invariant integrals of cosines of phase functions have tame gradients.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineGradient
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CovariantBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Criterion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseFirstOrder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseSmooth

/-!
# Integrals of cosines are tame

Let the integral over a compact set of parameters of the cosines of phase functions be gauge
invariant.  Then its gradient is a tame perturbation of the Chern-Simons-Dirac functional.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.isCauchyPath_cosineGradient`: the gradient is
  continuous in the norm of order one on the cylinder.
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_cosineGradient_le`: it grows at most linearly
  and has bounded spinors.
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.isTame`: it is tame.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : L → MonopoleFloer.Field Y → ℝ}
  {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {K : Set L}

omit [CompactSpace Y] [T2Space Y] [Nonempty Y] in
include he in
/-- The size of a smooth family of paths is a measurable function of the parameter. -/
theorem measurable_pathSize [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Measure (ℝ × Y)} [SFinite ρ]
    {D : Finset (Option (Fin 3))} (k : ℕ) {w : L → ℝ → Y → V}
    (hw : IsSmoothFunctionFamily fun p : ℝ × L => w p.2 p.1) :
    Measurable fun s => pathSize e ρ D k (w s) := by
  have h0 {w : L → ℝ → Y → V} (hw : IsSmoothFunctionFamily fun p : ℝ × L => w p.2 p.1) :
      Measurable fun s => ∫⁻ p, ‖w s p.1 p.2‖ₑ ^ 2 ∂ρ := by
    have hc : Continuous fun q : L × ℝ × Y => w q.1 q.2.1 q.2.2 :=
      (ContMDiff.continuous hw).comp
        (by fun_prop : Continuous fun q : L × ℝ × Y => ((q.2.1, q.1), q.2.2))
    exact (hc.enorm.measurable.pow_const 2).lintegral_prod_right'
  induction k generalizing w with
  | zero => exact h0 hw
  | succ k ih =>
    exact (h0 hw).add (Finset.measurable_fun_sum _ fun i _ =>
      ih (isSmoothFunctionFamily_pathDeriv he hw i))

namespace IsPhaseFunction

include he

omit [T2Space Y] in
/-- The gradient of a phase function along a path of pairs, times a function of the phase. -/
theorem isSmoothFunctionFamily_smul [FiniteDimensional ℝ L] (hc : IsPhaseFunction e c G)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    IsSmoothFunctionFamily fun (p : ℝ × L) y =>
      φ (c p.2 (z p.1)) • fieldFunction (G p.2 (z p.1)) y := by
  have hz' : IsSmoothFamily fun p : ℝ × L => z p.1 :=
    isSmoothFamily_iff.2 ((isSmoothFamily_iff.1 hz).comp_left contDiff_fst)
  obtain ⟨_, F, -, hF, h⟩ := hc.exists_expression he
  have h2 := hF.isSmoothFunctionFamily he (P := ℝ × L) contDiff_snd
    (z := fun p _ => fieldFunction (z p.1)) fun _ => isSmoothFamily_iff.1 hz'
  have h3 : (fun p : ℝ × L => F p.2 fun _ => fieldFunction (z p.1)) =
      fun p => fieldFunction (G p.2 (z p.1)) :=
    funext fun p => (h p.2 _ (isSmoothField_slice hz p.1)).2.symm
  rw [h3] at h2
  exact IsSmoothFunctionFamily.smul
    ((hφ.comp (hc.contDiff he contDiff_snd hz')).contMDiff.comp contMDiff_fst) h2

/-- The products with functions of the phase are bounded in the norm of order one. -/
theorem exists_pathSize_smul_le (hc : IsPhaseFunction e c G) (hK : IsCompact K) {φ : ℝ → ℝ}
    (hφ : IsBoundedSmooth φ) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ s ∈ K, ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t => fieldFunction (z t)) ≤ R →
      pathSize e (cylinderMeasure e) Finset.univ 1
        (fun t y => φ (c s (z t)) • fieldFunction (G s (z t)) y) ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_pathSize_le he hK R
  obtain ⟨C₁, h₁⟩ := exists_pathSize_comp_le he hφ
  obtain ⟨C₂, h₂⟩ := exists_pathSize_smul_le_of_time (V := FieldValue) he
  refine ⟨C₂ * (C₁ * (1 + C) * C), fun s hs z hz hR => ?_⟩
  have h3 : ContDiff ℝ ∞ fun t => c s (z t) := hc.contDiff he contDiff_const hz
  obtain ⟨h4, h5⟩ := hC s hs z hz hR
  refine (h₂ (fun t => φ (c s (z t))) _ (hφ.contDiff.comp h3)
    (isSmoothFamily_iff.1 (hc.isSmoothFamily he s hz))).trans ?_
  push_cast
  gcongr
  exact (h₁ (fun t _ => c s (z t)) (h3.contMDiff.comp contMDiff_fst)).trans (by gcongr)

/-- The products with functions of the phase are continuous in the norm of order one. -/
theorem isCauchyPath_smul (hc : IsPhaseFunction e c G) {φ : ℝ → ℝ} (hφ : IsBoundedSmooth φ) (s : L)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    (hzc : IsCauchyPath e 1 fun n t => fieldFunction (z n t)) :
    IsCauchyPath e 1 fun n t y => φ (c s (z n t)) • fieldFunction (G s (z n t)) y := by
  obtain ⟨h1, h2⟩ := hc.isCauchyPath he s hz hzc
  have h3 (n : ℕ) : ContDiff ℝ ∞ fun t => c s (z n t) := hc.contDiff he contDiff_const (hz n)
  exact IsCauchyPath.smul he (h1.comp he (fun n => (h3 n).contMDiff.comp contMDiff_fst) hφ)
    (fun n => hφ.contDiff.comp (h3 n)) h2
    fun n => isSmoothFamily_iff.1 (hc.isSmoothFamily he s (hz n))

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] {m : Measure L}
  [IsFiniteMeasureOnCompacts m]

omit [T2Space Y] in
/-- The gradient along a smooth path of pairs as a superposition of paths. -/
theorem fieldFunction_cosineGradient (hc : IsPhaseFunction e c G) (hK : IsCompact K)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (t : ℝ) (y : Y) :
    IntegrableOn (fun s => -Real.sin (c s (z t)) • fieldFunction (G s (z t)) y) K m ∧
      fieldFunction (cosineGradient m K c G (z t)) y =
        ∫ s in K, -Real.sin (c s (z t)) • fieldFunction (G s (z t)) y ∂m := by
  have h1 := ((hc.isSmoothFunctionFamily_smul he Real.contDiff_sin.neg
    hz).contDiff y).continuous.comp (Continuous.prodMk_right t)
  have h2 := h1.continuousOn.integrableOn_compact (μ := m) hK
  exact ⟨h2, Prod.ext (fst_integral h2).symm (snd_integral h2).symm⟩

/-- The gradient is bounded in the norm of order one. -/
theorem exists_pathSize_cosineGradient_le (hc : IsPhaseFunction e c G) (hK : IsCompact K)
    (R : ℝ≥0) : ∃ C : ℝ≥0, ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z →
      pathSize e (cylinderMeasure e) Finset.univ 1 (fun t => fieldFunction (z t)) ≤ R →
      pathSize e (cylinderMeasure e) Finset.univ 1
        (fun t => fieldFunction (cosineGradient m K c G (z t))) ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
  have hφ := isBoundedSmooth_cos 1 (Real.pi / 2)
  simp only [one_mul, Real.cos_add_pi_div_two] at hφ
  obtain ⟨C, hC⟩ := hc.exists_pathSize_smul_le he hK hφ R
  refine ⟨(m K).toNNReal * (C * (m K).toNNReal), fun z hz hR => ?_⟩
  rw [show (fun t => fieldFunction (cosineGradient m K c G (z t))) = _ from
    funext fun t => funext fun y => (hc.fieldFunction_cosineGradient he hK hz t y).2]
  refine (pathSize_setIntegral_le (m := m) he hK 1
    (hc.isSmoothFunctionFamily_smul he hφ.contDiff hz)).trans ?_
  push_cast
  rw [ENNReal.coe_toNNReal hK.measure_lt_top.ne, ← setLIntegral_const]
  exact mul_le_mul' le_rfl (setLIntegral_mono' hK.measurableSet fun s hs => hC s hs z hz hR)

/-- The gradient is continuous in the norm of order one. -/
theorem isCauchyPath_cosineGradient (hc : IsPhaseFunction e c G) (hK : IsCompact K)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n))
    (hzc : IsCauchyPath e 1 fun n t => fieldFunction (z n t)) :
    IsCauchyPath e 1 fun n t => fieldFunction (cosineGradient m K c G (z n t)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
  have hφ := isBoundedSmooth_cos 1 (Real.pi / 2)
  have hφ' := isBoundedSmooth_cos 1 (-(Real.pi / 2))
  simp only [one_mul, Real.cos_add_pi_div_two] at hφ
  simp only [one_mul, ← sub_eq_add_neg, Real.cos_sub_pi_div_two] at hφ'
  have hs (n : ℕ) := hc.isSmoothFunctionFamily_smul he hφ.contDiff (hz n)
  obtain ⟨R, hR⟩ := hzc.exists_le he fun n => isSmoothFamily_iff.1 (hz n)
  obtain ⟨C, hC⟩ := hc.exists_pathSize_smul_le he hK hφ R
  obtain ⟨C', hC'⟩ := hc.exists_pathSize_smul_le he hK hφ' R
  have h1 : Tendsto (fun p : ℕ × ℕ => ∫⁻ s in K, pathSize e (cylinderMeasure e) Finset.univ 1
      (fun t y => -Real.sin (c s (z p.1 t)) • fieldFunction (G s (z p.1 t)) y -
        -Real.sin (c s (z p.2 t)) • fieldFunction (G s (z p.2 t)) y) ∂m) atTop
      (𝓝 (∫⁻ s in K, 0 ∂m)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 2 * (C + C'))
      (.of_forall fun p => measurable_pathSize he 1 ((hs p.1).sub (hs p.2)))
      (.of_forall fun p => (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun s hsK => ?_))
      ?_ (ae_of_all _ fun s => hc.isCauchyPath_smul he hφ s hz hzc)
    · simp only [neg_smul, sub_neg_eq_add]
      refine (pathSize_add_le he 1 ?_ ?_).trans (by
        gcongr
        · simpa only [neg_smul] using hC s hsK _ (hz p.1) (hR p.1)
        · exact hC' s hsK _ (hz p.2) (hR p.2))
      · simpa only [neg_smul] using (hs p.1).comp_left (g := fun t => (t, s)) (by fun_prop)
      · exact (hc.isSmoothFunctionFamily_smul he hφ'.contDiff (hz p.2)).comp_left
          (g := fun t => (t, s)) (by fun_prop)
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (by norm_cast; exact ENNReal.coe_ne_top) hK.measure_lt_top.ne
  have h2 := ENNReal.Tendsto.const_mul h1 (a := m K) (.inr hK.measure_lt_top.ne)
  rw [lintegral_zero, mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun p => ?_
  have h3 : (fun t y => fieldFunction (cosineGradient m K c G (z p.1 t)) y -
      fieldFunction (cosineGradient m K c G (z p.2 t)) y) = fun t y => ∫ s in K,
        (-Real.sin (c s (z p.1 t)) • fieldFunction (G s (z p.1 t)) y -
          -Real.sin (c s (z p.2 t)) • fieldFunction (G s (z p.2 t)) y) ∂m := by
    funext t y
    obtain ⟨h4, h5⟩ := hc.fieldFunction_cosineGradient (m := m) he hK (hz p.1) t y
    obtain ⟨h6, h7⟩ := hc.fieldFunction_cosineGradient (m := m) he hK (hz p.2) t y
    rw [h5, h7, integral_sub h4 h6]
  simp only [h3]
  exact pathSize_setIntegral_le he hK 1 ((hs p.1).sub (hs p.2))

/-- The gradient grows at most linearly, and its spinor is bounded. -/
theorem exists_cosineGradient_le (hc : IsPhaseFunction e c G) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ x, IsSmoothField x → fieldNorm e 0 (cosineGradient m K c G x) ≤
        C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) ∧
      ∀ y, ‖(cosineGradient m K c G x).2 y‖ ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (sliceMeasure e) := by unfold sliceMeasure; infer_instance
  obtain ⟨C, hC⟩ := hc.exists_norm_le he hK
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, ∀ x : MonopoleFloer.Field Y, IsSmoothFamily (fun _ : ℝ => x) →
      pathSize e (sliceMeasure e) sliceDirections 0 (fun _ => fieldFunction x) ≤
        A * ENNReal.ofReal (fieldNorm e 0 x ^ 2) ∧ ENNReal.ofReal (fieldNorm e 0 x ^ 2) ≤
          A * pathSize e (sliceMeasure e) sliceDirections 0 fun _ => fieldFunction x :=
    (isSobolevNorm_slice he 0).imp fun A hA x hx => (hA _ hx).2
  refine ⟨(A + 1) * (m.real K * |C|), fun x hx => ?_⟩
  have hz : IsSmoothFamily fun _ : ℝ => x := isSmoothFamily_const hx
  set T := √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1
  have h1 (s : L) (hsK : s ∈ K) : pathSize e (sliceMeasure e) sliceDirections 0
      (fun _ y => -Real.sin (c s x) • fieldFunction (G s x) y) ≤
        A * ENNReal.ofReal ((|C| * T) ^ 2) := by
    refine le_trans (lintegral_mono fun p => ?_) ((hA _ (hc.isSmoothFamily he s hz)).1.trans ?_)
    · gcongr
      rw [enorm_smul]
      refine mul_le_of_le_one_left' ?_
      rw [← ofReal_norm, norm_neg]
      exact ENNReal.ofReal_le_one.2 (Real.abs_sin_le_one _)
    · gcongr
      · exact Real.sqrt_nonneg _
      · exact (hC s hsK x hx).1.trans (by gcongr; exact le_abs_self C)
  have h2 : ENNReal.ofReal (fieldNorm e 0 (cosineGradient m K c G x) ^ 2) ≤
      ENNReal.ofReal ((A * (m.real K * |C|) * T) ^ 2) := by
    refine (hA _ ((hc.isSuperposition he hK).isSmoothMap he hK |>.isSmoothFamily hz)).2.trans ?_
    rw [show (fun _ : ℝ => fieldFunction (cosineGradient m K c G x)) = _ from
      funext fun t => funext fun y => (hc.fieldFunction_cosineGradient he hK hz t y).2]
    refine (mul_le_mul' le_rfl ((pathSize_setIntegral_le (m := m) he hK 0
      (hc.isSmoothFunctionFamily_smul he Real.contDiff_sin.neg hz)).trans
        (mul_le_mul' le_rfl (setLIntegral_mono' hK.measurableSet h1)))).trans_eq ?_
    rw [setLIntegral_const, show (A * (m.real K * |C|) * T) ^ 2 =
      A * (m.real K * (A * (|C| * T) ^ 2 * m.real K)) by ring]
    have h3 := ofReal_measureReal (μ := m) hK.measure_lt_top.ne
    simp only [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_mul measureReal_nonneg,
      ENNReal.ofReal_mul (mul_nonneg A.coe_nonneg (sq_nonneg (|C| * T))), h3,
      ENNReal.ofReal_coe_nnreal]
  have hT : 0 ≤ T := by positivity
  refine ⟨?_, fun y => ?_⟩
  · refine ((pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2)).trans ?_
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · refine (norm_setIntegral_le_of_norm_le_const (C := |C|) hK.measure_lt_top
      fun s hs => ?_).trans ?_
    · rw [norm_smul, norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans
        (((hC s hs x hx).2 y).trans (le_abs_self C))
    · rw [mul_comm |C|]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left A.coe_nonneg)

/-- **Gauge invariant integrals of cosines have tame gradients.** -/
theorem isTame
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) (hc : IsPhaseFunction e c G) (hK : IsCompact K)
    (hg : ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x →
      ∫ s in K, Real.cos (c s (gaugeField he u g x)) ∂m = ∫ s in K, Real.cos (c s x) ∂m) :
    IsTame he u (cosineGradient m K c G) := by
  have hq := hc.isSuperposition he hK (m := m)
  have hs {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
      IsSmoothFamily fun t => cosineGradient m K c G (z t) :=
    (hq.isSmoothMap he hK).isSmoothFamily hz
  obtain ⟨C, hC⟩ := hc.exists_cosineGradient_le (m := m) he hK
  obtain ⟨A, hA⟩ := isSobolevNorm_cylinder he 1
  refine hq.isTame he hK (hc.isGradientOf_cosineGradient he hK) hg
    ⟨fun z hz => ⟨pathNormNat e 1 fun t => cosineGradient m K c G (z t), fun h _ => ?_⟩,
      fun z hz hzc ε hε => ?_⟩ ⟨C, fun x hx => (hC x hx).1⟩
    (exists_covariantNormSq_le he hu.1 hu.2 (hq.isSmoothMap he hK) (fun R => ?_)
      ⟨C, fun x hx => (hC x hx).2⟩)
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact le_rfl
  · have h1 : Tendsto (fun p : ℕ × ℕ => A * ENNReal.ofReal (pathNormNat e 1 (z p.1 - z p.2) ^ 2))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hzc.pow 2))
        (.inr (ENNReal.coe_ne_top (r := A)))
    have h2 : IsCauchyPath e 1 fun n t => fieldFunction (z n t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun p => (hA (z p.1 - z p.2) ⟨(hz p.1).1.sub (hz p.2).1, (hz p.1).2.sub (hz p.2).2⟩).2.1
    have h3 := ENNReal.Tendsto.const_mul (hc.isCauchyPath_cosineGradient (m := m) he hK hz h2)
      (.inr (ENNReal.coe_ne_top (r := A)))
    rw [mul_zero] at h3
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h3 (ENNReal.ofReal (ε ^ 2)) (by positivity)]
      with p hp h _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    obtain ⟨h4, -, h5⟩ := hA ((fun t => cosineGradient m K c G (z p.1 t)) -
      fun t => cosineGradient m K c G (z p.2 t))
        ⟨(hs (hz p.1)).1.sub (hs (hz p.2)).1, (hs (hz p.1)).2.sub (hs (hz p.2)).2⟩
    exact (pow_le_pow_iff_left₀ h4 hε.le two_ne_zero).1
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h5.trans hp))
  · obtain ⟨D, hD⟩ := hc.exists_pathSize_cosineGradient_le (m := m) he hK (A * (R ^ 2).toNNReal)
    refine ⟨√(A * D), fun z hz hR => Real.le_sqrt_of_sq_le
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((hA _ (hs hz)).2.2.trans ?_))⟩
    rw [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    gcongr
    refine hD z hz ((hA z hz).2.1.trans ?_)
    push_cast
    gcongr
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hA z hz).1 hR 2)

end IsPhaseFunction

end FurtherProofs.MonopoleKnot
