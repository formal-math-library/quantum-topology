/-
The operator `dd^c` and holomorphic maps.
-/
import Canon.Lemmas.Links3.Complex.ConjugateDerivative
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Published3.Complex.LeviForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The operator `dd^c` and holomorphic maps

The operator `dd^c` commutes with the pull-back along holomorphic maps.  It vanishes on the real
part of a holomorphic function and on the logarithm of its absolute value.

## Main results

* `Published3.ComplexForm.ddc_comp`: the pull-back along a holomorphic map.
* `Published3.ComplexForm.ddc_linear_comp`: the real part of a holomorphic function.
* `Published3.ComplexForm.ddc_log_norm_comp`: the logarithm of the absolute value.
-/

open Manifold Filter
open scoped Manifold ContDiff Topology
open Complex (I)

noncomputable section

namespace Published3.ComplexForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace E' Y] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real derivative of a map between complex manifolds is the complex one. -/
theorem hasMFDerivAt_restrictScalars {f : X → Y} {x : X} {D : E →L[ℂ] E'}
    (h : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x D) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x (D.restrictScalars ℝ : E →L[ℝ] E') :=
  ⟨h.1, HasFDerivWithinAt.restrictScalars ℝ (f' := D) h.2⟩

/-- The real derivative of a map between complex manifolds commutes with multiplication by `i`. -/
theorem mfderiv_I_smul {f : X → Y} {x : X} (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (I • v : E) =
      I • (show E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) := by
  rw [(hasMFDerivAt_restrictScalars h.hasMFDerivAt).mfderiv]
  exact map_smul (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x : E →L[ℂ] E') I v

/-- A holomorphic map is smooth as a map of real manifolds. -/
theorem contMDiffAt_real {f : X → Y} {x : X} (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ, E') ω Y]

/-- The two-form `dd^c φ` at a point depends only on `φ` near the point. -/
theorem ddc_congr {φ ψ : X → V} {x : X} (h : φ =ᶠ[𝓝 x] ψ) : ddc E φ x = ddc E ψ x := by
  refine extDeriv_congr_of_eventuallyEq (h.eventuallyEq_nhds.mono fun y hy => ?_)
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h' := extDeriv_congr_of_eventuallyEq (I := 𝓘(ℝ, E)) (η := ofFunction φ)
    (η' := ofFunction ψ) (hy.mono fun z hz => congrArg
      (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) z) (Fin 0)) hz)
  exact DFunLike.congr_fun h' fun i => (-I) • (show E from v i)

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- A smooth function read in the chart at a point. -/
theorem contDiffAt_chart {φ : X → V} {x : X} {n : WithTop ℕ∞}
    (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) n φ x) :
    ContDiffAt ℝ n (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have h' := (contMDiffAt_iff.1 h).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h'
  exact h'

theorem eventually_mdifferentiableAt {φ : X → V} {x : X}
    (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 2 φ x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) φ y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono fun y hy =>
    hy.mdifferentiableAt (by simp)

/-- The one-form `d^c φ` of a smooth function, read in a chart, is differentiable. -/
theorem differentiableAt_formInChart_dc {φ : X → V} {x : X}
    (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 2 φ x) :
    DifferentiableAt ℝ (formInChartB 𝓘(ℝ, E) x (dc (ofFunction φ))) (extChartAt 𝓘(ℝ, E) x x) :=
  (hasFDerivAt_dc (contDiffAt_chart h)).differentiableAt.congr_of_eventuallyEq
    (formInChart_dc_eventuallyEq (eventually_mdifferentiableAt h))

/-- The one-form `d^c φ` of a function commutes with the pull-back along holomorphic maps. -/
theorem dc_comp {f : X → Y} {x : X} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) {φ : Y → V}
    (hφ : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, V) φ (f x)) :
    dc (ofFunction (φ ∘ f)) x = pullback 𝓘(ℝ, E) 𝓘(ℝ, E') f (dc (ofFunction φ)) x := by
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x :=
    (hasMFDerivAt_restrictScalars hf.hasMFDerivAt).mdifferentiableAt
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  refine (dc_apply (hφ.comp x hf') v).trans ?_
  have h : (pullback 𝓘(ℝ, E) 𝓘(ℝ, E') f (dc (ofFunction φ)) x) ![v] =
      dc (ofFunction φ) (f x) ![show E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v] := by
    refine congrArg (dc (ofFunction φ) (f x)) (funext fun i => ?_)
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Subsingleton.elim i 0]
    rfl
  rw [h, dc_apply hφ, ← mfderiv_I_smul hf v, mfderiv_comp x hφ hf']
  rfl

/-- **The two-form `dd^c φ` commutes with the pull-back along holomorphic maps.** -/
theorem ddc_comp {f : X → Y} {x : X} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) {φ : Y → V}
    (hφ : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, V) 2 φ (f x)) :
    ddc E (φ ∘ f) x = pullback 𝓘(ℝ, E) 𝓘(ℝ, E') f (ddc E' φ) x := by
  have h₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  have h₂ : ∀ᶠ y in 𝓝 x, dc (ofFunction (φ ∘ f)) y =
      pullback 𝓘(ℝ, E) 𝓘(ℝ, E') f (dc (ofFunction φ)) y := by
    filter_upwards [h₁, hf.continuousAt.eventually (eventually_mdifferentiableAt hφ)] with y hy hy'
    exact dc_comp (hy.mdifferentiableAt (by simp)) hy'
  refine (extDeriv_congr_of_eventuallyEq h₂).trans
    (extDeriv_pullback_apply (h₁.mono fun y hy => contMDiffAt_real hy) ?_)
  exact (differentiableAt_formInChart_dc hφ).differentiableWithinAt

/-- The operator `dd^c` is additive. -/
theorem ddc_add {φ ψ : X → V} {x : X} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 2 φ x)
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 2 ψ x) :
    ddc E (φ + ψ) x = ddc E φ x + ddc E ψ x := by
  have h : ∀ᶠ y in 𝓝 x, dc (ofFunction (E := E) (φ + ψ)) y =
      dc (ofFunction φ) y + dc (ofFunction ψ) y := by
    filter_upwards [eventually_mdifferentiableAt hφ, eventually_mdifferentiableAt hψ] with y hy hy'
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    refine (dc_apply (hy.add hy') v).trans ?_
    rw [mfderiv_add hy hy']
    refine (neg_add _ _).trans ?_
    exact congrArg₂ (· + ·) (dc_apply hy v).symm (dc_apply hy' v).symm
  exact (extDeriv_congr_of_eventuallyEq h).trans
    (extDeriv_add_apply (differentiableAt_formInChart_dc hφ).differentiableWithinAt
      (differentiableAt_formInChart_dc hψ).differentiableWithinAt)

/-- **The real part of a holomorphic function** is pluriharmonic: `dd^c` vanishes on the composite
of a holomorphic map with a real linear map. -/
theorem ddc_linear_comp {f : X → E'} {x : X} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x)
    (L : E' →L[ℝ] V) (c : V) : ddc E (fun y => L (f y) + c) x = 0 := by
  have hL : ContDiff ℝ ω (fun w => L w + c) := L.contDiff.add contDiff_const
  have h₁ : ddc E' (fun w => L w + c) (f x) = 0 := by
    refine ContinuousAlternatingMap.ext_fin_two (E := E') fun u v => ?_
    have h₂ : fderiv ℝ (fun w => L w + c) = fun _ => L := funext fun w => by simp
    refine (extDeriv_dc_apply (hL.contDiffAt.of_le le_top) u v).trans ?_
    simp only [h₂, fderiv_fun_const, Pi.zero_apply, zero_apply, sub_self]
    rfl
  refine (ddc_comp hf (φ := fun w => L w + c) (hL.contDiffAt.of_le le_top).contMDiffAt).trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact DFunLike.congr_fun h₁ _

/-- **The logarithm of the absolute value** of a holomorphic function without zeros is
pluriharmonic. -/
theorem ddc_log_norm_comp {g : X → ℂ} {x : X} (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g x)
    (h0 : g x ≠ 0) : ddc E (fun y => Real.log (‖g y‖ ^ 2)) x = 0 := by
  have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => Complex.log (g y / g x)) x := by
    have h₂ : ContDiffAt ℂ ω (fun w => Complex.log (w / g x)) (g x) :=
      (Complex.contDiffAt_log (by simp [h0])).comp (g x) (contDiffAt_id.div_const (g x))
    exact h₂.contMDiffAt.comp x hg
  have h₃ : (fun y => Real.log (‖g y‖ ^ 2)) =ᶠ[𝓝 x] fun y =>
      ((2 : ℝ) • Complex.reCLM) (Complex.log (g y / g x)) + Real.log (‖g x‖ ^ 2) := by
    filter_upwards [hg.continuousAt.eventually_ne h0] with y hy
    change _ = 2 * (Complex.log (g y / g x)).re + _
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hy) (norm_ne_zero_iff.2 h0),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [ddc_congr h₃]
  exact ddc_linear_comp h₁ _ _

end Published3.ComplexForm

end
