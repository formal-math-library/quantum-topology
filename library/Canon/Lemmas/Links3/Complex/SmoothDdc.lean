/-
The two-form `dd^c φ` of a smooth function is smooth and closed.
-/
import Canon.Lemmas.Links3.Complex.Pluriharmonic

/-!
# The two-form `dd^c φ` is smooth and closed

## Main results

* `Published3.ComplexForm.contDiffWithinAt_ddc`: where `φ` is smooth, so is `dd^c φ`.
* `Published3.ComplexForm.extDeriv_ddc`: where `φ` is smooth, `dd^c φ` is closed.
-/

open Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.ComplexForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The one-form `d^c φ` is smooth where `φ` is smooth. -/
theorem contDiffWithinAt_dc {φ : X → V} {x : X} (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ x) :
    ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, E) x (dc (ofFunction φ))) (Set.range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) x x) := by
  have h₁ := contDiffAt_chart h
  have h₂ : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, E) x x),
      DifferentiableAt ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) z :=
    ((h₁.of_le (WithTop.coe_le_coe.2 le_top : ((1 : ℕ∞) : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun z hz => hz.differentiableAt (by simp)
  refine ContDiffAt.contDiffWithinAt ?_
  refine ((oneForm E V).contDiff.contDiffAt.comp _
    (h₁.fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq ?_
  refine (formInChart_dc_eventuallyEq (eventually_mdifferentiableAt
    (h.of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞)))).trans ?_
  exact h₂.mono fun z hz => dc_eq hz

/-- **The two-form `dd^c φ` is smooth** where `φ` is smooth. -/
theorem contDiffWithinAt_ddc {φ : X → V} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ y) :
    ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, E) x (ddc E φ)) (Set.range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) x x) := by
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 h
  exact contDiffWithinAt_formInChart_extDeriv hUo (fun y hy => contDiffWithinAt_dc (hU y hy)) hx

/-- **The two-form `dd^c φ` is closed** where `φ` is smooth. -/
theorem extDeriv_ddc {φ : X → V} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ φ y) :
    extDeriv 𝓘(ℝ, E) (ddc E φ) x = 0 := by
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 h
  exact extDeriv_extDeriv_apply hUo (fun y hy => contDiffWithinAt_dc (hU y hy)) hx

end Published3.ComplexForm

end
