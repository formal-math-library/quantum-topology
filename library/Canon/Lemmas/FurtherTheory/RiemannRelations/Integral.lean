/-
The integral of a holomorphic form along a continuously differentiable curve.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.Winding
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals along continuously differentiable curves

The pull-back of a holomorphic form along a curve of class `C¹` is continuous, and its integral is
a primitive of the form along the curve.

## Main definitions

* `IsCovariant θ`: the coefficients `θ` in the charts are those of one form.
* `formAlong θ γ`: the pull-back, read in the chart at each point.

## Main results

* `formAlong_eq`: it may be read in any chart.
* `isPrimitiveAlong_integral`.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface CurveField.Complex
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The form `θ` on the velocity of the curve `γ`, in the chart at each point. -/
def formAlong (θ : atlas ℂ X → ℂ → ℂ) (γ : ℝ → X) (t : ℝ) : ℂ :=
  θ ⟨chartAt ℂ (γ t), chart_mem_atlas ℂ (γ t)⟩ (chartAt ℂ (γ t) (γ t)) *
    deriv (fun s => chartAt ℂ (γ t) (γ s)) t

/-- The coefficients in the charts are those of one form. -/
def IsCovariant (θ : atlas ℂ X → ℂ → ℂ) : Prop :=
  ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
    θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z

variable [RiemannSurface X] {θ : atlas ℂ X → ℂ → ℂ} {γ : ℝ → X}

/-- The form on the velocity may be read in any chart. -/
theorem formAlong_eq (hθ : IsCovariant θ) (hγ : Continuous γ) {t : ℝ} {e : atlas ℂ X}
    (he : γ t ∈ e.1.source) (hd : DifferentiableAt ℝ (fun s => e.1 (γ s)) t) :
    formAlong θ γ t = θ e (e.1 (γ t)) * deriv (fun s => e.1 (γ s)) t := by
  set e' : atlas ℂ X := ⟨chartAt ℂ (γ t), chart_mem_atlas ℂ (γ t)⟩ with he'
  have hs' : γ t ∈ e'.1.source := mem_chart_source ℂ (γ t)
  set T := e.1.symm.trans e'.1
  have hT : ∀ y ∈ e.1.source, T (e.1 y) = e'.1 y := fun y hy => by simp [T, e.1.left_inv hy]
  have hs : e.1 (γ t) ∈ T.source := by simp [T, e.1.left_inv he, e.1.map_source he, hs']
  have h1 : HasDerivAt (fun s => T (e.1 (γ s)))
      (deriv T (e.1 (γ t)) * deriv (fun s => e.1 (γ s)) t) t := by
    have h2 := ((differentiableAt_transition e' e hs).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t hd.hasDerivAt
    refine h2.congr_deriv ?_
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]
  have h3 : (fun s => chartAt ℂ (γ t) (γ s)) =ᶠ[𝓝 t] fun s => T (e.1 (γ s)) := by
    filter_upwards [hγ.continuousAt.eventually (e.1.open_source.mem_nhds he)] with s hs
    exact (hT _ hs).symm
  rw [formAlong, h3.deriv_eq, h1.deriv, hθ e' e _ hs, hT _ he]
  ring

omit [RiemannSurface X] in
/-- A curve of class `C¹` read in a chart. -/
theorem contDiffAt_chart (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    ContDiffAt ℝ 1 (fun s => chartAt ℂ (γ t) (γ s)) t := by
  have h := (contMDiffAt_iff_target.1 (hγ t)).2
  simpa [Function.comp_def] using contMDiffAt_iff_contDiffAt.1 h

/-- Next to each parameter the pull-back is read in one chart. -/
theorem eventually_formAlong_eq (hθ : IsCovariant θ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun s => chartAt ℂ (γ t) (γ s)) s ∧
      γ s ∈ (chartAt ℂ (γ t)).source ∧
      formAlong θ γ s = θ ⟨chartAt ℂ (γ t), chart_mem_atlas ℂ (γ t)⟩ (chartAt ℂ (γ t) (γ s)) *
        deriv (fun s => chartAt ℂ (γ t) (γ s)) s := by
  filter_upwards [(contDiffAt_chart hγ t).eventually (by simp),
    hγ.continuous.continuousAt.eventually
      ((chartAt ℂ (γ t)).open_source.mem_nhds (mem_chart_source ℂ (γ t)))] with s h1 h2
  have h3 := h1.differentiableAt one_ne_zero
  exact ⟨h3, h2, formAlong_eq hθ hγ.continuous
    (e := ⟨chartAt ℂ (γ t), chart_mem_atlas ℂ (γ t)⟩) h2 h3⟩

/-- The pull-back along a curve of class `C¹` of a form which is continuous at its points is
continuous. -/
theorem continuous_formAlong (hθ : IsCovariant θ)
    (hc : ∀ t, ContinuousAt (θ (chartMem (γ t))) (chartAt ℂ (γ t) (γ t)))
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) : Continuous (formAlong θ γ) :=
  continuous_iff_continuousAt.2 fun t => by
    set e : atlas ℂ X := ⟨chartAt ℂ (γ t), chart_mem_atlas ℂ (γ t)⟩
    have hg := contDiffAt_chart hγ t
    have h1 : ContinuousAt (fun s => θ e (e.1 (γ s))) t :=
      ContinuousAt.comp (f := fun s => e.1 (γ s)) (hc t) hg.continuousAt
    have h2 : ContinuousAt (deriv fun s => e.1 (γ s)) t :=
      ((hg.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))).congr
          (Eventually.of_forall fun _ => fderiv_apply_one_eq_deriv)
    exact (h1.mul h2).congr ((eventually_formAlong_eq hθ hγ t).mono fun s hs => hs.2.2.symm)

/-- The pull-back of a holomorphic form along a curve of class `C¹` is continuous. -/
theorem continuous_formAlong_of_mem (hθ : θ ∈ holomorphicOneForms X)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) : Continuous (formAlong θ γ) :=
  continuous_formAlong (fun e e' => (hθ e e').2.2) (fun t =>
    ((hθ (chartMem (γ t)) (chartMem (γ t))).1.differentiableAt
      ((chartAt ℂ (γ t)).open_target.mem_nhds (mem_chart_target ℂ (γ t)))).continuousAt) hγ

/-- **The integral of a holomorphic form along a curve** of class `C¹` is a primitive. -/
theorem isPrimitiveAlong_integral (hθ : θ ∈ holomorphicOneForms X)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    IsPrimitiveAlong θ γ fun t => ∫ x in (0 : ℝ)..t, formAlong θ γ x := fun t => by
  set Φ : ℝ → ℂ := fun t => ∫ x in (0 : ℝ)..t, formAlong θ γ x
  have hΦ : ∀ s, HasDerivAt Φ (formAlong θ γ s) s := fun s =>
    ((continuous_formAlong_of_mem hθ hγ).integral_hasStrictDerivAt 0 s).hasDerivAt
  set e : atlas ℂ X := ⟨chartAt ℂ (γ t), chart_mem_atlas ℂ (γ t)⟩
  have hte := mem_chart_target ℂ (γ t)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.1.open_target _ hte
  obtain ⟨G, hG⟩ := ((hθ e e).1.mono hball).isExactOn_ball
  have hG' : ∀ᶠ z in 𝓝 (e.1 (γ t)), HasDerivAt G (θ e z) z :=
    (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr)).mono hG
  refine ⟨e, mem_chart_source ℂ (γ t), fun z => G z + (Φ t - G (e.1 (γ t))),
    hG'.mono fun z hz => hz.add_const _, ?_⟩
  have h0 : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s => Φ s - G (e.1 (γ s))) 0 s := by
    filter_upwards [eventually_formAlong_eq (fun e e' => (hθ e e').2.2) hγ t,
      (contDiffAt_chart hγ t).continuousAt.eventually hG'] with s h1 h2
    have h3 := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1.1.hasDerivAt
    refine ((hΦ s).sub h3).congr_deriv ?_
    rw [h1.2.2, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨ε, hε, hI⟩ := Metric.eventually_nhds_iff_ball.1 h0
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  have h4 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
    (fun w hw => (hI w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hI w hw).deriv) hs (Metric.mem_ball_self hε)
  linear_combination h4

end FurtherTheory.RiemannRelations
