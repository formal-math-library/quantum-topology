/-
Parallel sections of bundles without curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormInCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Basic

/-!
# Parallel sections of bundles without curvature

A metric bundle whose curvature vanishes near a point has a parallel section near this point with
any given value there.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_coordinateForm`: the potential in a gauge, in
  coordinates.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_gradient_eq_zero`: the sections.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {x : M} {k : T.Index}

/-- The curvature vanishes in all gauges where it vanishes. -/
theorem gaugeCurvature_eq_zero_of_curvatureMap (h : ∀ i j, F.curvatureMap i j x = 0)
    (hk : x ∈ T.source k) (i j : Fin n) : F.gaugeCurvature k i j x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ContinuousLinearMap.ext fun q => ?_
  obtain ⟨p, rfl⟩ := (F.turn k x).surjective q
  rw [← sum_turn_curvatureMap hk]
  simp [h]

/-- **The potential in a gauge, in coordinates.**  It is flat where the curvature vanishes. -/
theorem exists_coordinateForm (F : MetricBundle T V) (k : T.Index) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U) {p : P → T.piece k}
    (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p U) : ∃ A : P → P →L[ℝ] V →L[ℝ] V, ContDiffOn ℝ ∞ A U ∧
      (∀ x v, A x v = ∑ i, (T.isLocalFrameOn_gaugeFrame k).coeff i (p x)
        (mfderiv 𝓘(ℝ, P) I p x v) • F.gaugeForm k i (p x)) ∧
      ∀ x ∈ U, (∀ i j, F.gaugeCurvature k i j (p x) = 0) → ∀ v w,
        fderiv ℝ A x v w - fderiv ℝ A x w v + ⁅A x v, A x w⁆ = 0 := by
  set he := T.isLocalFrameOn_gaugeFrame k
  have hB (i : Fin n) : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ fun z : T.piece k => F.gaugeForm k i z :=
    fun z => (F.contMDiffAt_gaugeForm z.2 i).comp z (contMDiff_subtype_val z)
  obtain ⟨A, hA, hAe, hAd⟩ := exists_formPullback he hU hp hB
  refine ⟨A, hA, hAe, fun x hx h v w => ?_⟩
  have h1 (a b : Fin n) : frameDeriv (T.gaugeFrame k) a (fun z => F.gaugeForm k b z) (p x) =
      frameDeriv (T.gauge k) a (F.gaugeForm k b) (p x) :=
    (T.frameDeriv_gaugeFrame k
      ((F.contMDiffAt_gaugeForm (p x).2 b).mdifferentiableAt (by simp)) a).trans
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun p _ => map_smul _ _ _)).symm
  have h2 : ⁅A x v, A x w⁆ = ∑ a, ∑ b, (he.coeff a (p x) (mfderiv 𝓘(ℝ, P) I p x v) *
      he.coeff b (p x) (mfderiv 𝓘(ℝ, P) I p x w)) •
        ⁅F.gaugeForm k a (p x), F.gaugeForm k b (p x)⁆ := by
    rw [hAe, hAe]
    simp only [Ring.lie_def, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub,
      Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => congrArg (· • _) (mul_comm _ _)))
  rw [hAd x hx, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h3 := h a b
  simp only [h1, T.structureFunction_gaugeFrame, MetricBundle.gaugeCurvature] at h3 ⊢
  rw [← smul_add, sub_add_eq_add_sub, h3, smul_zero]

/-- **Parallel sections near a point** of a bundle without curvature. -/
theorem exists_gradient_eq_zero (h : ∀ᶠ y in 𝓝 x, ∀ i j, F.curvatureMap i j y = 0) (v : V) :
    ∃ f : M → V, f x = v ∧ ∀ᶠ y in 𝓝 x, F.IsSmoothAt f y ∧ F.gradient f y = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index x
  set he := T.isLocalFrameOn_gaugeFrame k
  let x' : T.piece k := ⟨x, T.mem_source_index x⟩
  set φ := extChartAt I x'
  have h0 : φ.target ∩ φ.symm ⁻¹' {y | ∀ i j, F.curvatureMap i j (y : M) = 0} ∈ 𝓝 (φ x') := by
    refine Filter.inter_mem (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x')))) ?_
    refine (continuousAt_extChartAt_symm x').preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact (continuousAt_subtype_val (x := x')).eventually h
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.1 h0
  obtain ⟨A, hA, hAe, hA0⟩ := F.exists_coordinateForm k (Metric.isOpen_ball (x := φ x') (ε := r))
    ((contMDiffOn_extChartAt_symm x').mono fun y hy => (hrS hy).1)
  have hAf : PropertyP.IsFlatAlong (ContinuousLinearMap.id ℝ E) A (Metric.ball (φ x') r) := by
    refine ⟨hA, fun y s s' q hy => ?_⟩
    have h1 := DFunLike.congr_fun (hA0 y hy
      (gaugeCurvature_eq_zero_of_curvatureMap (hrS hy).2 (φ.symm y).2) s s') q
    exact h1
  obtain ⟨g, hg, hg0⟩ := PropertyP.exists_isParallelAlong hAf Metric.isOpen_ball
    (σ := fun y => y - φ x') (fun y s => add_sub_right_comm y s _)
    (contDiff_id.sub contDiff_const) (fun y hy τ hτ => by
      have h1 : y - (1 - τ) • (y - φ x') - φ x' = τ • (y - φ x') := by module
      rw [ContinuousLinearMap.id_apply, mem_ball_iff_norm, h1, norm_smul,
        Real.norm_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt (mem_ball_iff_norm.1 hy))
    (h := fun _ => F.turn k x v) contDiffOn_const
  let f (y : M) : V := (F.turn k y).symm (g (extChartAt I x y))
  have hf (y : M) : F.read k f y = g (extChartAt I x y) := (F.turn k y).apply_symm_apply _
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (chartAt H x).source :=
    contMDiffOn_extChartAt
  have h2 : ∀ᶠ y in 𝓝 x, extChartAt I x y ∈ Metric.ball (φ x') r :=
    (continuousAt_extChartAt x).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  refine ⟨f, ?_, ?_⟩
  · have h3 : g (extChartAt I x x) = F.turn k x v := hg0 _ (Metric.mem_ball_self hr) (sub_self _)
    rw [show f x = (F.turn k x).symm (g (extChartAt I x x)) from rfl, h3,
      LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [h2, (chartAt H x).open_source.mem_nhds (mem_chart_source H x),
    (T.isOpen_source k).mem_nhds (T.mem_source_index x)] with y hyb hyc hyk
  let y' : T.piece k := ⟨y, hyk⟩
  have h3 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x) y :=
    h1.contMDiffAt ((chartAt H x).open_source.mem_nhds hyc)
  have h4 : ContDiffAt ℝ ∞ g (extChartAt I x y) :=
    hg.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)
  have h5 : F.IsSmoothAt f y := (isSmoothAt_iff hyk).2
    ((h4.comp_contMDiffAt h3).congr_of_eventuallyEq (Filter.Eventually.of_forall hf))
  have hyφ : y' ∈ φ.source := by
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact hyc
  refine ⟨h5, (F.forms.turn k y).injective (PiLp.ext fun i => ?_)⟩
  have h6 := frameDeriv_read (x := y') h5.isDiffAt i
  have h7 : ∀ (z : T.piece k) (w : TangentSpace I z), z = y' → (w : E) = T.gaugeFrame k i y' →
      ∑ j, he.coeff j z w • F.gaugeForm k j z = F.gaugeForm k i y := by
    rintro _ _ rfl rfl
    exact Manifold.ofFrame_apply_frame he (fun j z => F.gaugeForm k j z) i y'
  have h8 : frameDeriv (T.gaugeFrame k) i (fun z => F.read k f z) y' =
      -F.gaugeForm k i y (F.read k f y) := by
    have h9 : (fun z : T.piece k => F.read k f z) = g ∘ φ := funext fun z => hf z
    have h10 : DifferentiableAt ℝ g (φ y') := h4.differentiableAt (by simp)
    have h11 : MDifferentiableAt I 𝓘(ℝ, E) φ y' :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hyφ)
    have h12 := HasMFDerivAt.comp y' h10.hasFDerivAt.hasMFDerivAt h11.hasMFDerivAt
    rw [frameDeriv, h9, h12.mfderiv]
    have h13 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ y') :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x').contMDiffAt (Filter.mem_of_superset
        (Metric.isOpen_ball.mem_nhds hyb) fun z hz => (hrS hz).1)).mdifferentiableAt (by simp)
    have h14 := (h13.hasMFDerivAt.comp y' h11.hasMFDerivAt).congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [(isOpen_extChartAt_source x').mem_nhds hyφ] with z hz
      exact (φ.left_inv hz).symm)
    have h15 : A (φ y') (mfderiv I 𝓘(ℝ, E) φ y' (T.gaugeFrame k i y')) = F.gaugeForm k i y :=
      (hAe _ _).trans (h7 _ _ (φ.left_inv hyφ)
        (DFunLike.congr_fun (h14.mfderiv.symm.trans mfderiv_id) (T.gaugeFrame k i y')))
    refine (hg.fderiv_eq (φ y') (mfderiv I 𝓘(ℝ, E) φ y' (T.gaugeFrame k i y')) hyb).trans ?_
    exact congrArg₂ (fun (L : V →L[ℝ] V) q => -L q) h15 (hf y).symm
  rw [map_zero, F.forms_turn_apply]
  exact (sub_eq_neg_self.1 (h6.symm.trans h8)).trans rfl

end FurtherProofs.InstantonKnot.MetricBundle
