/-
The gradient of the Chern-Simons-Dirac functional is in the kernel of the adjoint of the gauge
action.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Operator

/-!
# The gradient is orthogonal to the gauge orbits

The perturbed gradient at a pair is orthogonal to the gauge orbit, so the adjoint of the
infinitesimal action of the gauge group vanishes on it.

## Main results

* `FurtherProofs.MonopoleKnot.orbitAdjoint_gradient`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- **The gradient is orthogonal to the gauge orbits**, point by point. -/
theorem orbitAdjoint_gradient (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hx : IsSmoothField x) : orbitAdjoint he u x (gradient he u q x) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hg := isSmoothMap_gradient hn hq.smooth
  have hh : IsSmoothField (gradient he u q x) := isSmoothField_apply hg hx
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (orbitAdjoint he u x (gradient he u q x)) :=
    (isSmoothExtended_pairHessian hn hq.smooth hx (w := (0, gradient he u q x))
      ⟨contMDiff_const, hh⟩).1
  have hc (y y' : MonopoleFloer.Field Y) : fieldInner e y y' = fieldInner e y' y := by
    simp only [fieldInner, real_inner_comm, mul_comm]
  have h := fieldInner_orbitDirection (he := he) hn hx hh hf
  rw [hc, fieldInner_gradient_orbitDirection hf hu hu0 hq hx] at h
  have := isOpenPosMeasure_frameVolume he
  have h1 := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg _)
    (integrable_frameVolume he (hf.continuous.mul hf.continuous))).1 h.symm
  have h2 := ((hf.continuous.mul hf.continuous).ae_eq_iff_eq (frameVolume e)
    (continuous_const (y := (0 : ℝ)))).1 h1
  exact funext fun y => mul_self_eq_zero.1 (congrFun h2 y)

end FurtherProofs.MonopoleKnot
