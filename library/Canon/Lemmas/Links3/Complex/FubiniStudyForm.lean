/-
The Fubini–Study form of a holomorphic vector function.
-/
import Canon.Lemmas.Links3.Complex.LogNorm
import Canon.Published3.Complex.FubiniStudyForm
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The Fubini–Study form of a holomorphic vector function

## Main results

* `Published3.ComplexForm.fubiniStudyForm_apply`: the form in terms of the derivative.
* `Published3.ComplexForm.fubiniStudyForm_smul`: it depends only on the lines.
* `Published3.ComplexForm.fubiniStudyForm_comp`: the pull-back along a holomorphic map.
* `Published3.ComplexForm.fubiniStudyForm_eq`: vector functions that span the same lines have the
  same form.
-/

open Manifold
open scoped Manifold ContDiff InnerProductSpace LinearAlgebra.Projectivization Topology

noncomputable section

namespace Published3.ComplexForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

omit [InnerProductSpace ℂ V] in
/-- The Fubini–Study form at a point depends only on the vectors near the point. -/
theorem fubiniStudyForm_congr {v w : X → V} {x : X} (h : v =ᶠ[nhds x] w) :
    fubiniStudyForm E v x = fubiniStudyForm E w x :=
  congrArg ((4 * Real.pi)⁻¹ • ·)
    (ddc_congr (h.mono fun _ hy => congrArg (fun a : V => Real.log (‖a‖ ^ 2)) hy) : _ = _)

/-- **The Fubini–Study form depends only on the lines**: it does not change when the vectors are
multiplied by a holomorphic function without zeros. -/
theorem fubiniStudyForm_smul {f : X → ℂ} {v : X → V} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) (hf0 : f x ≠ 0)
    (hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 2 v x) (hv0 : v x ≠ 0) :
    fubiniStudyForm E (fun y => f y • v y) x = fubiniStudyForm E v x :=
  congrArg ((4 * Real.pi)⁻¹ • ·) (ddc_log_norm_sq_smul hf hf0 hv hv0 : _ = _)

/-- **The pull-back along a holomorphic map** `f` of the form of `v` is the form of `v ∘ f`. -/
theorem fubiniStudyForm_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y] {f : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) {v : Y → V}
    (hv : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, V) 2 v (f x)) (hv0 : v (f x) ≠ 0) :
    fubiniStudyForm E (v ∘ f) x = pullback 𝓘(ℝ, E) 𝓘(ℝ, E') f (fubiniStudyForm E' v) x :=
  congrArg ((4 * Real.pi)⁻¹ • ·) (ddc_comp hf (contMDiffAt_log_norm_sq hv hv0) : _ = _)

/-- **The Fubini–Study form in terms of the derivative** `D` of the vector function. -/
theorem fubiniStudyForm_apply {v : X → V} {x : X} (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x)
    (h0 : v x ≠ 0) {D : E →L[ℂ] V} (hD : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, V) v x D) (a b : E) :
    fubiniStudyForm E v x ![a, b] =
      ((⟪D a, D b⟫_ℂ).im / ‖v x‖ ^ 2 - (⟪D a, v x⟫_ℂ * ⟪v x, D b⟫_ℂ).im / ‖v x‖ ^ 4) /
        Real.pi := by
  refine (congrArg ((4 * Real.pi)⁻¹ * ·) (ddc_log_norm_sq_comp hv h0 hD a b)).trans ?_
  field_simp

/-- A vector that spans a line is not zero. -/
theorem ne_zero_of_submodule_eq {W : Type*} [AddCommGroup W] [Module ℂ W] {L : ℙ ℂ W} {v : W}
    (h : L.submodule = Submodule.span ℂ {v}) : v ≠ 0 := by
  rintro rfl
  have h₁ := L.finrank_submodule
  rw [h, Submodule.span_zero_singleton, finrank_bot] at h₁
  exact zero_ne_one h₁

/-- Two holomorphic functions whose values span the same lines differ by a holomorphic factor, so
that they have the same Fubini–Study form. -/
theorem fubiniStudyForm_eq {v w : X → V} {x : X} (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x)
    (hw : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω w x) (hv0 : v x ≠ 0) (hw0 : w x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, w y ∈ Submodule.span ℂ {v y}) :
    fubiniStudyForm E w x = fubiniStudyForm E v x := by
  have h₁ : ∀ u : X → V, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω u x →
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => ⟪v x, u y⟫_ℂ) x := fun u hu =>
    (innerSL ℂ (v x)).contDiff.contMDiff.contMDiffAt.comp x hu
  have hn : ⟪v x, v x⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hv0
  let f : X → ℂ := fun y => ⟪v x, w y⟫_ℂ / ⟪v x, v y⟫_ℂ
  have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x :=
    (contDiffAt_fst.div contDiffAt_snd hn : ContDiffAt ℂ ω (fun p : ℂ × ℂ => p.1 / p.2)
      (⟪v x, w x⟫_ℂ, ⟪v x, v x⟫_ℂ)).contMDiffAt.comp x ((h₁ w hw).prodMk_space (h₁ v hv))
  have h₂ : w =ᶠ[𝓝 x] fun y => f y • v y := by
    filter_upwards [h, (h₁ v hv).continuousAt.eventually_ne hn] with y hy hy'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
    simp only [f]
    rw [← hc, inner_smul_right, mul_div_cancel_right₀ _ hy']
  have hf0 : f x ≠ 0 := fun h0 => hw0 (h₂.self_of_nhds.trans (by simp [h0]))
  rw [fubiniStudyForm_congr h₂]
  exact fubiniStudyForm_smul hf hf0 (contMDiffAt_real_two hv) hv0

end Published3.ComplexForm

end
