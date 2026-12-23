/-
The gradients of integrals of cosines of phase functions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SuperposedMap

/-!
# Gradients of integrals of cosines

The gradient of an integral of cosines of phase functions is an integral of expressions in smoothing
operators, and it is bounded by the total mass of the measure.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_abs_deriv_le`
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.isSuperposition`
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.isGradientOf_cosineGradient`
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_pathNormNat_le`
-/

open scoped Manifold ContDiff Real Quaternion RealInnerProductSpace ENNReal NNReal
open MeasureTheory Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

variable {c : L → MonopoleFloer.Field Y → ℝ}
  {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {K : Set L}

omit [Nonempty Y] in
/-- The gradients of phase functions have bounded products with other pairs. -/
theorem IsPhaseFunction.exists_abs_deriv_le (hc : IsPhaseFunction e c G) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ s ∈ K, ∀ x h, IsSmoothField x → IsSmoothField h →
      |deriv (fun a : ℝ => c s (x + a • h)) 0| ≤
        C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) * fieldNorm e 0 h := by
  obtain ⟨C, hC⟩ := hc.exists_norm_le he hK
  refine ⟨C, fun s hs x h hx hh => ?_⟩
  rw [(hc.isGradientOf he s x h hx hh).deriv]
  exact (abs_fieldInner_le he (hc.isSmoothField he s hx) hh).trans
    (mul_le_mul_of_nonneg_right (hC s hs x hx).1 (Real.sqrt_nonneg _))

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]

omit [T2Space Y] in
/-- The gradients of the cosines are expressions, and for every measure the gradient of the integral
is the integral of these. -/
private theorem exists_expression_sin (hc : IsPhaseFunction e c G) (hK : IsCompact K) :
    ∃ F : L → (ℕ → Y → FieldValue) → Y → FieldValue, IsExpression e ∅ F ∧
      ∀ x, IsSmoothField x →
        (∀ s, F s (fun _ => fieldFunction x) =
          fun y => -Real.sin (c s x) • fieldFunction (G s x) y) ∧
        ∀ (m : Measure L) [IsFiniteMeasureOnCompacts m], fieldFunction (cosineGradient m K c G x) =
          fun y => ∫ s in K, F s (fun _ => fieldFunction x) y ∂m := by
  obtain ⟨F, F', hF, hF', h⟩ := hc.exists_expression he
  have h1 := hF.comp (IsSmoothing.mean (ζ := fun _ => 1) (ν := fun _ => 1) contMDiff_const
    contMDiff_const ((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]))) (isBoundedSmooth_cos 1 (π / 2)) hF'
  refine ⟨_, h1, fun x hx => ?_⟩
  have h2 (s : L) (y : Y) : Real.cos (1 * (1 * ∫ y, 1 * ((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])) (F s (fun _ => fieldFunction x) y)
        ∂frameVolume e) + π / 2) • F' s (fun _ => fieldFunction x) y =
      -Real.sin (c s x) • fieldFunction (G s x) y := by
    simp [(h s x hx).1, (h s x hx).2, Real.cos_add_pi_div_two]
  refine ⟨fun s => funext (h2 s), fun m _ => funext fun y => ?_⟩
  have hi : IntegrableOn (fun s => -Real.sin (c s x) • fieldFunction (G s x) y) K m := by
    simp only [← h2]
    exact ((h1.isSmoothFunctionFamily he (P := L) contDiff_id fun _ => isSmoothFunctionFamily_const
      (hx.1.prodMk_space hx.2)).contDiff y).continuous.continuousOn.integrableOn_compact hK
  simp only [h2]
  exact Prod.ext ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).integral_comp_comm hi)
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).integral_comp_comm hi)

variable {m : Measure L} [IsFiniteMeasureOnCompacts m]

omit [T2Space Y] in
/-- The gradient of an integral of cosines is an integral of expressions in smoothing operators. -/
theorem IsPhaseFunction.isSuperposition (hc : IsPhaseFunction e c G) (hK : IsCompact K) :
    IsSuperposition e m K (cosineGradient m K c G) := by
  obtain ⟨F, hF, h⟩ := exists_expression_sin he hc hK
  exact ⟨F, hF, fun x hx => (h x hx).2 m⟩

omit [T2Space Y] in
/-- **The gradient of an integral of cosines.** -/
theorem IsPhaseFunction.isGradientOf_cosineGradient (hc : IsPhaseFunction e c G)
    (hK : IsCompact K) :
    IsGradientOf e (fun x => ∫ s in K, Real.cos (c s x) ∂m) (cosineGradient m K c G) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (m.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  intro x h hx hh
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  -- the derivative under the integral sign
  obtain ⟨F, F₁, hF, -, hFc⟩ := hc.exists_expression he
  have hs : IsSmoothFunctionFamily fun (p : ℝ × L) (_ : Y) => Real.cos (c p.2 (x + p.1 • h)) := by
    have h1 := IsSmoothing.isSmoothFunctionFamily he (IsSmoothing.mean (e := e) (ζ := fun _ => 1)
      (ν := fun _ => 1) contMDiff_const contMDiff_const ((ContinuousLinearMap.proj 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])))
          (hF.isSmoothFunctionFamily_prod he (z := fun r _ => fieldFunction (x + r • h)) fun _ =>
            isSmoothFamily_iff.1 (isSmoothFamily_add_smul hx hh))
    refine (Real.contDiff_cos.contMDiff.comp h1).congr fun p => ?_
    simp [(hFc p.1.2 _ (isSmoothField_add_smul hx hh p.1.1)).1]
  have h1 := congrFun (congrFun (pathDeriv_setIntegral (e := e) (m := m) hK
    (u := fun s r _ => Real.cos (c s (x + r • h))) hs none) 0) y₀
  refine ((isSmoothFunctionFamily_setIntegral (m := m) hK
    (u := fun s r _ => Real.cos (c s (x + r • h))) hs).differentiableAt y₀ 0).hasDerivAt.congr_deriv
      (h1.trans ?_)
  -- the order of the integrals
  obtain ⟨F', hF', hFs⟩ := exists_expression_sin he hc hK
  obtain ⟨h2, h3⟩ := hFs x hx
  obtain ⟨B, hB⟩ : ∃ B : Y → FieldValue →L[ℝ] ℝ, B = fun y => (innerSL ℝ (h.2 y)).comp
      (.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]) + (1 / 4 : ℝ) • (∑ k, h.1 y k • ContinuousLinearMap.proj k).comp
        (.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]) := ⟨_, rfl⟩
  have hi (q : MonopoleFloer.Field Y) :
      fieldInner e q h = ∫ y, B y (fieldFunction q y) ∂frameVolume e :=
    integral_congr_ae (ae_of_all _ fun y => by
      simp [hB, fieldFunction, real_inner_comm, mul_comm])
  have hv : Continuous fun p : L × Y => F' p.1 (fun _ => fieldFunction x) p.2 :=
    ContMDiff.continuous (hF'.isSmoothFunctionFamily he (P := L) contDiff_id fun _ =>
      isSmoothFunctionFamily_const (hx.1.prodMk_space hx.2))
  have h4 : Continuous fun p : L × Y => B p.2 (F' p.1 (fun _ => fieldFunction x) p.2) := by
    have h4 := hh.1.continuous
    have h5 := hh.2.continuous
    rw [hB]
    fun_prop
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_univ (X := Y))).exists_bound_of_continuousOn h4.continuousOn
  have h5 (s : L) : pathDeriv e none (fun r (_ : Y) => Real.cos (c s (x + r • h))) 0 y₀ =
      ∫ y, B y (F' s (fun _ => fieldFunction x) y) ∂frameVolume e := by
    have h5 := (hc.isGradientOf he s x h hx hh).cos.deriv
    simp only [zero_smul, add_zero] at h5
    refine h5.trans ?_
    rw [hi, ← integral_const_mul]
    simp only [h2 s, map_smul, smul_eq_mul]
  simp only [h5]
  rw [integral_integral_swap (f := fun s y => B y (F' s (fun _ => fieldFunction x) y))
    (Integrable.of_bound h4.aestronglyMeasurable M
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK.measurableSet)).mono fun p hp =>
        hM p ⟨hp, mem_univ _⟩)), hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [h3 m]
  exact (B y).integral_comp_comm
    ((hv.comp (Continuous.prodMk_left y)).continuousOn.integrableOn_compact hK)

/-- The gradient of an integral of cosines is bounded by the total mass. -/
theorem IsPhaseFunction.exists_pathNormNat_le (hc : IsPhaseFunction e c G) (hK : IsCompact K)
    (k : ℕ) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    ∃ C : ℝ, ∀ (m : Measure L) [IsFiniteMeasure m],
      pathNormNat e k (fun t => cosineGradient m K c G (z t)) ≤ C * m.real K := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (cylinderMeasure e) := by unfold cylinderMeasure; infer_instance
  obtain ⟨F, hF, h⟩ := exists_expression_sin he hc hK
  obtain ⟨A, hA⟩ := isSobolevNorm_cylinder he (max k 2)
  obtain ⟨B, hB⟩ := isSobolevNorm_cylinder he k
  have hzs (i : ℕ) : IsSmoothFunctionFamily fun t => (fun _ : ℕ => fieldFunction (z t)) i :=
    isSmoothFamily_iff.1 hz
  obtain ⟨C, hC⟩ := hF.exists_pathSize_le he (isScale_cylinder he) hK le_rfl (le_max_right k 2)
    (A * (pathNormNat e (max k 2) z ^ 2).toNNReal) 0
  refine ⟨√(B * C), fun m _ => ?_⟩
  have h1 := (pathSize_setIntegral_le (m := m) (ρ := cylinderMeasure e) (D := Finset.univ) he hK
    (max k 2) (u := fun s t => F s fun _ => fieldFunction (z t))
    (hF.isSmoothFunctionFamily_prod he hzs)).trans (mul_le_mul' le_rfl
      (setLIntegral_mono' hK.measurableSet fun s hs => hC s hs _ hzs (hA z hz).2.1))
  have h2 (t : ℝ) : fieldFunction (cosineGradient m K c G (z t)) =
      fun y => ∫ s in K, F s (fun _ => fieldFunction (z t)) y ∂m :=
    (h (z t) (isSmoothField_of_family (P := ℝ) (isSmoothFamily_comp hz contDiff_const))).2 m
  have h3 := hB (fun t => cosineGradient m K c G (z t)) (isSmoothFamily_iff.2 (by
    simpa only [h2] using hF.isSmoothFunctionFamily_setIntegral he (m := m) hK hzs))
  have h4 := h3.2.2.trans (mul_le_mul' le_rfl (pathSize_mono (le_max_left k 2) _))
  simp only [h2] at h4
  have h5 := h4.trans (mul_le_mul' le_rfl h1)
  simp only [Finset.prod_empty, mul_one, lintegral_const, Measure.restrict_apply_univ,
    ← ofReal_measureReal (μ := m) (s := K)] at h5
  refine (sq_le_sq₀ h3.1 (by positivity)).1 ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (h5.trans_eq ?_))
  rw [mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_pow measureReal_nonneg]
  ring

end FurtherProofs.MonopoleKnot
