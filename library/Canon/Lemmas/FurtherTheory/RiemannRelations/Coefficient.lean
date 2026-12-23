/-
Holomorphic forms given by their coefficients in the preferred charts.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Canon.Lemmas.FurtherTheory.RiemannRelations.Relations

/-!
# Forms as functions

A one-form on a Riemann surface may be written as the function of its coefficients, the coefficient
at a point being taken in the preferred chart there.

## Main definitions

* `formOf η`: the form with the coefficients `η`.

## Main results

* `formOf_mem`: the form is holomorphic if its coefficients in charts are analytic.
* `loopIntegral_formOf`: integrals along curves.
* `formOf_coefficient`: every holomorphic form arises.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface TopologicalRecursion CurveField.Complex
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The form whose coefficient at `p` in the preferred chart is `η p`. -/
def formOf (η : X → ℂ) (e : atlas ℂ X) : ℂ → ℂ :=
  e.1.target.indicator fun z => η (e.1.symm z) * deriv (chartAt ℂ (e.1.symm z) ∘ e.1.symm) z

theorem formOf_apply (η : X → ℂ) (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target) :
    formOf η e z = η (e.1.symm z) * deriv (chartAt ℂ (e.1.symm z) ∘ e.1.symm) z :=
  indicator_of_mem hz _

/-- The coefficient of the form in the preferred chart. -/
theorem formOf_eq_chartCoeff [IsManifold 𝓘(ℂ) ω X] (η : X → ℂ) {p : X} {z : ℂ}
    (hz : z ∈ (chartAt ℂ p).target) : formOf η (chartMem p) z = chartCoeff η p z :=
  formOf_apply η (chartMem p) hz

variable [RiemannSurface X]

/-- The coefficients in the charts are those of one form. -/
theorem isCovariant_formOf (η : X → ℂ) : IsCovariant (formOf η) := fun e e' z hz => by
  have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  have hT : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz'.2
  rw [formOf_apply η e' hz'.1, formOf_apply η e hT, symm_transition e e' hz]
  set q := e'.1.symm z
  have h1 : (e'.1.symm.trans e.1) z ∈ (e.1.symm.trans (chartMem q).1).source := by
    refine ⟨hT, show e.1.symm _ ∈ (chartAt ℂ q).source from ?_⟩
    rw [symm_transition e e' hz]
    exact mem_chart_source ℂ q
  have h2 := (differentiableAt_transition (chartMem q) e h1).hasDerivAt.comp z
    (differentiableAt_transition e e' hz).hasDerivAt
  have h3 : chartAt ℂ q ∘ e'.1.symm =ᶠ[𝓝 z]
      (e.1.symm.trans (chartMem q).1) ∘ (e'.1.symm.trans e.1) := by
    filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
    exact congrArg (chartAt ℂ q) (symm_transition e e' hw).symm
  rw [h3.deriv_eq, h2.deriv]
  exact (mul_assoc _ _ _).symm

/-- A form with analytic coefficients in the preferred charts is holomorphic. -/
theorem formOf_mem {η : X → ℂ}
    (h : ∀ p, AnalyticAt ℂ (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)) :
    formOf η ∈ holomorphicOneForms X := fun e e' => by
  refine ⟨fun z hz => ?_, fun z hz => indicator_of_notMem hz _,
    isCovariant_formOf η e e'⟩
  set q := e.1.symm z with hq
  have hs : z ∈ (e.1.symm.trans (chartMem q).1).source := ⟨hz, mem_chart_source ℂ q⟩
  have hval : (e.1.symm.trans (chartMem q).1) z = chartAt ℂ q q := rfl
  have h1 : DifferentiableAt ℂ (formOf η (chartMem q)) (chartAt ℂ q q) :=
    (h q).differentiableAt.congr_of_eventuallyEq
      (by filter_upwards [(chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with w hw
          exact formOf_eq_chartCoeff η hw)
  have h2 : DifferentiableAt ℂ (fun w => formOf η (chartMem q)
      ((e.1.symm.trans (chartMem q).1) w) * deriv (e.1.symm.trans (chartMem q).1) w) z :=
    (DifferentiableAt.comp z (hval ▸ h1) (differentiableAt_transition _ e hs)).mul
      (((differentiableOn_transition (chartMem q) e).deriv
        (e.1.symm.trans (chartMem q).1).open_source).differentiableAt
          ((e.1.symm.trans (chartMem q).1).open_source.mem_nhds hs))
  refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(e.1.symm.trans (chartMem q).1).open_source.mem_nhds hs] with w hw
  exact isCovariant_formOf η (chartMem q) e w hw

omit [RiemannSurface X] in
/-- The value of the form at a point in the preferred chart. -/
theorem formOf_self (η : X → ℂ) (p : X) : formOf η (chartMem p) (chartAt ℂ p p) = η p := by
  rw [formOf_apply η (chartMem p) (mem_chart_target ℂ p)]
  have h : (chartMem p).1.symm (chartAt ℂ p p) = p :=
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have h1 : chartAt ℂ p ∘ (chartMem p).1.symm =ᶠ[𝓝 (chartAt ℂ p p)] id := by
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with w hw
    exact (chartAt ℂ p).right_inv hw
  rw [h, h1.deriv_eq, deriv_id, mul_one]

omit [RiemannSurface X] in
/-- The integral of the form along a curve. -/
theorem loopIntegral_formOf [IsManifold 𝓘(ℂ) ω X] (η : X → ℂ) (γ : ℝ → X) :
    loopIntegral (formOf η) γ = integralAlong η γ := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact congrArg (· * _) (formOf_self η (γ t))

omit [RiemannSurface X] in
/-- Every holomorphic form is the form of its coefficients. -/
theorem formOf_coefficient {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms X) :
    formOf (fun p => θ (chartMem p) (chartAt ℂ p p)) = θ := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · rw [formOf_apply _ e hz]
    exact ((hθ (chartMem (e.1.symm z)) e).2.2 z ⟨hz, mem_chart_source ℂ _⟩).symm
  · rw [(hθ e e).2.1 hz]
    exact indicator_of_notMem hz _

/-- The coefficients of a holomorphic form are analytic. -/
theorem analyticAt_chartCoeff {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms X) (p : X) :
    AnalyticAt ℂ (chartCoeff (fun p => θ (chartMem p) (chartAt ℂ p p)) p)
      (extChartAt 𝓘(ℂ) p p) := by
  have h1 := ((hθ (chartMem p) (chartMem p)).1.analyticOnNhd (chartAt ℂ p).open_target) _
    (mem_chart_target ℂ p)
  refine h1.congr ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with w hw
  rw [← formOf_eq_chartCoeff _ hw, formOf_coefficient hθ]

end FurtherTheory.RiemannRelations
