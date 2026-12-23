/-
Gauge invariant functions whose gradient grows at most linearly in the spinor.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Function

/-!
# Functions with a gradient of linear growth

The gradient of a tame perturbation grows at most linearly in the spinor.  So the gauge invariant
function with this gradient is bounded by the size of the spinor and of any gauge transform of the
pair.

## Main result

* `FurtherProofs.MonopoleKnot.abs_sub_zero_le`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **Gauge invariant functions** whose gradient grows at most linearly in the spinor. -/
theorem abs_sub_zero_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {f : MonopoleFloer.Field Y → ℝ} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hf : ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x)
    (hfq : IsGradientOf e f q) (hq : ∀ x, IsSmoothField x → IsSmoothField (q x)) {B : ℝ}
    (hB : ∀ x, IsSmoothField x →
      fieldNorm e 0 (q x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    |f x - f 0| ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) *
      fieldNorm e 0 (gaugeField he u g x) := by
  set x' := gaugeField he u g x
  have hx' : IsSmoothField x' :=
    isSmoothField_gaugeField (SeibergWitten.contMDiff_direction he u hu hu0) hg hx
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hB0 : 0 ≤ B := by
    have h := (Real.sqrt_nonneg _).trans (hB 0 h0)
    simpa using h
  have h1 (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖fieldInner e (q (0 + s • x')) x'‖ ≤
      B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) * fieldNorm e 0 x' := by
    have hs' := isSmoothField_add_smul h0 hx' s
    refine (abs_fieldInner_le he (hq _ hs') hx').trans
      (mul_le_mul_of_nonneg_right ((hB _ hs').trans ?_) (Real.sqrt_nonneg _))
    refine mul_le_mul_of_nonneg_left (add_le_add_left (Real.sqrt_le_sqrt ?_) _) hB0
    refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
      (integrable_frameVolume he (hx.2.continuous.norm.pow 2)) (ae_of_all _ fun y => ?_)
    have h2 : ‖x'.2 y‖ = ‖x.2 y‖ := SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _
    simp only [zero_add]
    change ‖s • x'.2 y‖ ^ 2 ≤ _
    rw [norm_smul, h2, Real.norm_of_nonneg hs.1]
    exact pow_le_pow_left₀ (by have := hs.1; positivity)
      (mul_le_of_le_one_left (norm_nonneg _) hs.2.le) 2
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hfq.hasDerivAt_line h0 hx' s).hasDerivWithinAt) h1
  rw [← hf g hg x hx]
  simpa using h2

end FurtherProofs.MonopoleKnot
