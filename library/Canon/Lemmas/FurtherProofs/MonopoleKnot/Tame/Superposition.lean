/-
Integrals of smooth families of functions over compact sets of parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathSize

/-!
# Superpositions

The integral of a smooth family of functions on a three-manifold over a compact set of parameters,
for any measure on the parameters, is smooth and may be differentiated under the integral sign.  Its
size is bounded by the integral of the sizes.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothFunctionFamily_setIntegral`: smooth families.
* `FurtherProofs.MonopoleKnot.pathSize_setIntegral_le`: the size of a superposition of paths.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
  {m : Measure L} [IsFiniteMeasureOnCompacts m] {K : Set L}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The integral of a smooth family over a compact set of parameters, read in a chart, and its
derivative. -/
theorem contDiffOn_setIntegral_chart (hK : IsCompact K) {u : L → P → Y → V}
    (hu : IsSmoothFunctionFamily fun p : P × L => u p.2 p.1) (x₀ : Y) :
    ContDiffOn ℝ ∞ (fun q : P × Space => ∫ s in K, u s q.1 ((extChartAt (𝓡 3) x₀).symm q.2) ∂m)
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target) ∧
    ∀ q : P × Space, q.2 ∈ (extChartAt (𝓡 3) x₀).target → ∀ v, fderiv ℝ
      (fun q : P × Space => ∫ s in K, u s q.1 ((extChartAt (𝓡 3) x₀).symm q.2) ∂m) q v =
        ∫ s in K, fderiv ℝ
          (fun q : P × Space => u s q.1 ((extChartAt (𝓡 3) x₀).symm q.2)) q v ∂m := by
  set φ := extChartAt (𝓡 3) x₀
  have hU : IsOpen (univ ×ˢ φ.target : Set (P × Space)) :=
    isOpen_univ.prod (isOpen_extChartAt_target_of_boundaryless x₀)
  have hf : ContDiffOn ℝ ∞ (fun r : (P × Space) × L => u r.2 r.1.1 (φ.symm r.1.2))
      ((univ ×ˢ φ.target) ×ˢ univ) :=
    (hu.contDiffOn_chart x₀).comp (g := fun q : (P × L) × Space => u q.1.2 q.1.1 (φ.symm q.2))
      (f := fun r : (P × Space) × L => ((r.1.1, r.2), r.1.2)) (by fun_prop) fun r hr =>
        ⟨mem_univ _, hr.1.2⟩
  refine ⟨?_, fun q hq v => ?_⟩
  · simpa only [one_smul] using ParametricSetIntegral.contDiffOn_setIntegral (μ := m)
      (w := fun _ => 1) hU uniqueDiffOn_univ hK (subset_univ K) continuousOn_const hf
  · have hqU : q ∈ (univ ×ˢ φ.target : Set (P × Space)) := ⟨mem_univ _, hq⟩
    have h := ParametricSetIntegral.fderiv_setIntegral_apply (μ := m) (w := fun _ => 1) hU
      uniqueDiffOn_univ hK (subset_univ K) continuousOn_const (hf.of_le (by simp)) hqU v
    simp only [one_smul] at h
    refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_))
    have hs : (univ ×ˢ φ.target) ×ˢ univ ∈ 𝓝 (q, s) :=
      (hU.prod isOpen_univ).mem_nhds ⟨hqU, mem_univ s⟩
    have h1 := ((hf.contDiffAt hs).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun q => (q, s)) q (hasFDerivAt_prodMk_left q s)
    simp only [fderivWithin_of_mem_nhds hs]
    exact (DFunLike.congr_fun h1.fderiv v).symm

/-- **The superposition of a smooth family is a smooth family.** -/
theorem isSmoothFunctionFamily_setIntegral (hK : IsCompact K) {u : L → P → Y → V}
    (hu : IsSmoothFunctionFamily fun p : P × L => u p.2 p.1) :
    IsSmoothFunctionFamily fun p y => ∫ s in K, u s p y ∂m := fun q => by
  set φ := extChartAt (𝓡 3) q.2
  have hq : q.2 ∈ φ.source := mem_extChartAt_source q.2
  have hφ : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, P × Space) ∞
      (fun q : P × Y => (q.1, φ q.2)) q :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp q contMDiffAt_snd)
  refine (((contDiffOn_setIntegral_chart (m := m) hK hu q.2).1.contDiffAt ((isOpen_univ.prod
    (isOpen_extChartAt_target_of_boundaryless q.2)).mem_nhds (x := (q.1, φ q.2))
      ⟨mem_univ _, φ.map_source hq⟩)).contMDiffAt.comp q hφ).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((isOpen_extChartAt_source q.2).mem_nhds hq)] with r hr
  simp only [Function.comp_apply]
  rw [φ.left_inv hr]

omit [CompleteSpace V] in
/-- The derivatives of a path of functions, read in a chart. -/
theorem pathDeriv_eq_fderiv {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u)
    (i : Option (Fin 3)) (t : ℝ) (y : Y) : pathDeriv e i u t y =
      fderiv ℝ (fun q : ℝ × Space => u q.1 ((extChartAt (𝓡 3) y).symm q.2))
        (t, extChartAt (𝓡 3) y y)
        (i.elim (1, 0) fun i => (0, chartVectorField (e i) y (extChartAt (𝓡 3) y y))) := by
  set φ := extChartAt (𝓡 3) y
  have hy : φ.symm (φ y) = y := φ.left_inv (mem_extChartAt_source y)
  have hd := (((hu.contDiffOn_chart y).contDiffAt ((isOpen_univ.prod
    (isOpen_extChartAt_target_of_boundaryless y)).mem_nhds (x := (t, φ y))
      ⟨mem_univ _, mem_extChartAt_target y⟩)).differentiableAt (by simp)).hasFDerivAt
  cases i with
  | none =>
    refine Eq.trans ?_ (hd.comp_hasDerivAt (f := fun s => (s, φ y)) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (φ y)))).deriv
    simp only [Function.comp_def, φ, hy, pathDeriv]
  | some i =>
    exact (frameDeriv_eq_fderiv (hu.contMDiff t) i y).trans
      (DFunLike.congr_fun (hd.comp (f := fun z => (t, z)) (φ y)
        (hasFDerivAt_prodMk_right t (φ y))).fderiv _)

/-- Differentiation under the integral sign. -/
theorem pathDeriv_setIntegral (hK : IsCompact K) {u : L → ℝ → Y → V}
    (hu : IsSmoothFunctionFamily fun p : ℝ × L => u p.2 p.1) (i : Option (Fin 3)) :
    pathDeriv e i (fun t y => ∫ s in K, u s t y ∂m) =
      fun t y => ∫ s in K, pathDeriv e i (u s) t y ∂m := by
  funext t y
  rw [pathDeriv_eq_fderiv (isSmoothFunctionFamily_setIntegral hK hu),
    (contDiffOn_setIntegral_chart hK hu y).2 _ (mem_extChartAt_target y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact (pathDeriv_eq_fderiv (hu.comp_left (g := fun t => (t, s)) (by fun_prop)) i t y).symm

variable [MeasurableSpace Y] [BorelSpace Y] {ρ : Measure (ℝ × Y)} {D : Finset (Option (Fin 3))}

theorem sum_lintegral_le {S ι : Type*} [MeasurableSpace S] (D : Finset ι) (f : ι → S → ℝ≥0∞)
    (μ : Measure S) :
    ∑ i ∈ D, ∫⁻ s, f i s ∂μ ≤ ∫⁻ s, ∑ i ∈ D, f i s ∂μ := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

/-- **The size of a superposition** is bounded by the integral of the sizes. -/
theorem pathSize_setIntegral_le [FiniteDimensional ℝ L] [SFinite ρ]
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (hK : IsCompact K) (k : ℕ) {u : L → ℝ → Y → V}
    (hu : IsSmoothFunctionFamily fun p : ℝ × L => u p.2 p.1) :
    pathSize e ρ D k (fun t y => ∫ s in K, u s t y ∂m) ≤
      m K * ∫⁻ s in K, pathSize e ρ D k (u s) ∂m := by
  have : IsFiniteMeasure (m.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have h0 : ∀ {u : L → ℝ → Y → V}, IsSmoothFunctionFamily (fun p : ℝ × L => u p.2 p.1) →
      ∫⁻ p, ‖∫ s in K, u s p.1 p.2 ∂m‖ₑ ^ 2 ∂ρ ≤
        m K * ∫⁻ s in K, ∫⁻ p, ‖u s p.1 p.2‖ₑ ^ 2 ∂ρ ∂m := fun {u} hu => by
    have hc : Continuous fun q : (ℝ × Y) × L => u q.2 q.1.1 q.1.2 :=
      hu.continuous.comp (by fun_prop : Continuous fun q : (ℝ × Y) × L => ((q.1.1, q.2), q.1.2))
    rw [← lintegral_lintegral_swap (hc.enorm.measurable.pow_const 2).aemeasurable,
      ← lintegral_const_mul' _ _ hK.measure_lt_top.ne]
    refine lintegral_mono fun p => ?_
    have h := lintegral_sq_le (μ := m.restrict K)
      (hc.comp (by fun_prop : Continuous fun s : L => (p, s))).enorm.measurable.aemeasurable
    rw [Measure.restrict_apply_univ] at h
    exact (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans h
  induction k generalizing u with
  | zero => exact h0 hu
  | succ k ih =>
    calc _ ≤ (m K * ∫⁻ s in K, ∫⁻ p, ‖u s p.1 p.2‖ₑ ^ 2 ∂ρ ∂m) +
          ∑ i ∈ D, m K * ∫⁻ s in K, pathSize e ρ D k (pathDeriv e i (u s)) ∂m := by
          refine add_le_add (h0 hu) (Finset.sum_le_sum fun i _ => ?_)
          rw [pathDeriv_setIntegral hK hu]
          exact ih (isSmoothFunctionFamily_pathDeriv he hu i)
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← mul_add]
          gcongr
          exact (add_le_add_right (sum_lintegral_le _ _ _) _).trans (le_lintegral_add _ _)

/-- **The mean value inequality**: the size of an increment. -/
theorem pathSize_sub_le [SFinite ρ] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (k : ℕ)
    {u : ℝ → ℝ → Y → V} (hu : IsSmoothFunctionFamily fun p : ℝ × ℝ => u p.2 p.1) {C : ℝ≥0∞}
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, pathSize e ρ D k (fun t y => deriv (fun r => u r t y) s) ≤ C) :
    pathSize e ρ D k (fun t y => u 1 t y - u 0 t y) ≤ C := by
  have hsw : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, p.1) := by fun_prop
  have hd : IsSmoothFunctionFamily fun p : ℝ × ℝ => fun y => deriv (fun r => u r p.1 y) p.2 :=
    (isSmoothFunctionFamily_pathDeriv he (u := fun t r => u r t) (hu.comp_left hsw) none).comp_left
      hsw
  have h1 : (fun t y => u 1 t y - u 0 t y) =
      fun t y => ∫ s in Icc (0 : ℝ) 1, deriv (fun r => u r t y) s := by
    funext t y
    have hc : ContDiff ℝ ∞ fun r => u r t y :=
      (hu.contDiff y).comp (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => (t, r))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_deriv_eq_sub (fun s _ => hc.differentiable (by simp) s)
        ((hc.continuous_deriv (by simp)).intervalIntegrable 0 1)]
  rw [h1]
  refine (pathSize_setIntegral_le he isCompact_Icc k hd).trans ?_
  refine (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Icc hC)).trans_eq ?_
  simp

end FurtherProofs.MonopoleKnot
