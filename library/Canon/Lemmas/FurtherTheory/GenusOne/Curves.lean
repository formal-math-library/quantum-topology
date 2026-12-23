/-
Curves and forms on a Riemann surface of genus one in the coordinate of the plane.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Torus

/-!
# Curves and forms on a quotient of the plane

Along a holomorphic local homeomorphism of the plane onto a Riemann surface the curves of the plane
become curves of the surface, and the forms of the surface functions of the plane.

## Main definition

* `FurtherTheory.GenusOne.speed`: the derivative of the map in the charts of the surface.

## Main results

* `FurtherTheory.GenusOne.formAlong_comp`: a form along the image of a curve of the plane.
* `FurtherTheory.GenusOne.contMDiff_comp`: the image of a smooth curve is smooth.
* `FurtherTheory.GenusOne.analyticAt_mul_speed`: a holomorphic form is an analytic function.
-/

noncomputable section

open Filter Set TopologicalRecursion StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

namespace FurtherTheory.GenusOne

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {τ : ℂ} {p : ℂ → X}

/-- The derivative of the map `p` at `z` in the chart at `p z`. -/
def speed (p : ℂ → X) (z : ℂ) : ℂ := deriv (chartAt ℂ (p z) ∘ p) z

/-- It is periodic. -/
theorem speed_eq_of_eq (h : IsTorusMap τ p) {z w : ℂ} (hzw : p z = p w) :
    speed p z = speed p w := by
  have hfun : chartAt ℂ (p w) ∘ p = fun v => (chartAt ℂ (p w) ∘ p) (v + (w - z)) :=
    funext fun v => congrArg (chartAt ℂ _) (h.apply_add hzw).symm
  rw [speed, hzw, hfun, deriv_comp_add_const, add_sub_cancel, speed]

variable [RiemannSurface X]

/-- It does not vanish. -/
theorem speed_ne_zero (h : IsTorusMap τ p) (z : ℂ) : speed p z ≠ 0 :=
  (h.differentiableAt_chart_comp ⟨_, chart_mem_atlas ℂ (p z)⟩ (mem_chart_source ℂ (p z))).2

/-- In the chart at `p z` the map is analytic. -/
theorem analyticAt_chart_comp (h : IsTorusMap τ p) (z : ℂ) :
    AnalyticAt ℂ (chartAt ℂ (p z) ∘ p) z := by
  have hd : DifferentiableOn ℂ (chartAt ℂ (p z) ∘ p) (p ⁻¹' (chartAt ℂ (p z)).source) := fun w hw =>
    (h.differentiableAt_chart_comp ⟨_, chart_mem_atlas ℂ (p z)⟩ hw).1.differentiableWithinAt
  exact hd.analyticAt (((chartAt ℂ (p z)).open_source.preimage
    h.mdifferentiable.continuous).mem_nhds (mem_chart_source ℂ (p z)))

/-- The velocity of the image of a curve. -/
theorem velocity_comp (h : IsTorusMap τ p) {c : ℝ → ℂ} {c' : ℂ} {t : ℝ} (hc : HasDerivAt c c' t) :
    velocity (p ∘ c) t = speed p (c t) * c' := by
  have h1 := (analyticAt_chart_comp h (c t)).differentiableAt.hasDerivAt
  simpa [velocity, speed, Function.comp_def] using (h1.comp t hc).deriv

/-- A form along the image of a curve. -/
theorem formAlong_comp (h : IsTorusMap τ p) (η : X → ℂ) {c : ℝ → ℂ} {c' : ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) : formAlong η (p ∘ c) t = η (p (c t)) * speed p (c t) * c' := by
  rw [formAlong, velocity_comp h hc, Function.comp_apply, mul_assoc]

/-- The image of a smooth curve is smooth. -/
theorem contMDiff_comp (h : IsTorusMap τ p) {n : WithTop ℕ∞} {c : ℝ → ℂ} (hc : ContDiff ℝ n c) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) n (p ∘ c) := fun t => by
  refine contMDiffAt_iff.2
    ⟨(h.mdifferentiable.continuous.comp hc.continuous).continuousAt, ?_⟩
  have h1 : ContDiffAt ℝ n (chartAt ℂ (p (c t)) ∘ p) (c t) :=
    (analyticAt_chart_comp h (c t)).contDiffAt.restrict_scalars ℝ
  simpa [Function.comp_def, chartAt_self_eq] using (h1.comp t hc.contDiffAt).contDiffWithinAt

/-- Near `z` a form in the coordinate of the plane is its coefficient in the chart at `p z` times
the derivative of the map. -/
theorem eventually_mul_speed_eq (h : IsTorusMap τ p) (η : X → ℂ) (z : ℂ) : ∀ᶠ w in 𝓝 z,
    η (p w) * speed p w = chartCoeff η (p z) (chartAt ℂ (p z) (p w)) *
      deriv (chartAt ℂ (p z) ∘ p) w := by
  filter_upwards [h.mdifferentiable.continuous.continuousAt.preimage_mem_nhds
    ((chartAt ℂ (p z)).open_source.mem_nhds (mem_chart_source ℂ (p z)))] with w hw
  have h1 := h.deriv_chart_comp ⟨_, chart_mem_atlas ℂ (p w)⟩ ⟨_, chart_mem_atlas ℂ (p z)⟩
    (mem_chart_source ℂ (p w)) hw
  have h2 : (extChartAt 𝓘(ℂ) (p z)).symm (chartAt ℂ (p z) (p w)) = p w :=
    (chartAt ℂ (p z)).left_inv hw
  have h3 : extChartAt 𝓘(ℂ) (p w) ∘ (extChartAt 𝓘(ℂ) (p z)).symm =
      (chartAt ℂ (p z)).symm.trans (chartAt ℂ (p w)) := rfl
  rw [speed, h1, chartCoeff, h2, h3, mul_assoc]

/-- A form that is holomorphic at `p z` is an analytic function at `z`. -/
theorem analyticAt_mul_speed (h : IsTorusMap τ p) {η : X → ℂ} {z : ℂ}
    (hη : AnalyticAt ℂ (chartCoeff η (p z)) (extChartAt 𝓘(ℂ) (p z) (p z))) :
    AnalyticAt ℂ (fun w => η (p w) * speed p w) z :=
  ((AnalyticAt.comp (g := chartCoeff η (p z)) (f := chartAt ℂ (p z) ∘ p) hη
    (analyticAt_chart_comp h z)).mul (analyticAt_chart_comp h z).deriv).congr
      ((eventually_mul_speed_eq h η z).mono fun _ hw => hw.symm)

end FurtherTheory.GenusOne

end
