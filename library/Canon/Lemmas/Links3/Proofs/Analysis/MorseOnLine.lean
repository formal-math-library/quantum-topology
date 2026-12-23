import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicPeaks
import Canon.Published3.Analysis.MorseOnLine

/-!
# Simple critical points on the line

The critical points of a differentiable function of one variable are non-degenerate exactly when
they are simple zeros of the derivative.

## Main results

* `Published3.Links.hasSimpleCriticalPoints_iff`
-/

open scoped Manifold

namespace Published3.Links

/-- **Simple critical points.**  For a differentiable function on the line the condition of the
proofs, on the first two derivatives, is the official one. -/
theorem hasSimpleCriticalPoints_iff {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Canon.HasSimpleCriticalPoints f ↔ HasNondegenerateCriticalPoints f := by
  refine forall_congr' fun x => ?_
  have h0 : Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) f x ↔ deriv f x = 0 := by
    rw [Manifold.isCriticalPoint_iff_fderiv, and_iff_right (hf x), ContinuousLinearMap.ext_ring_iff]
    rfl
  rw [h0]
  refine imp_congr_right fun h => ?_
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, ← Manifold.isCriticalPoint_iff_fderiv,
    and_iff_right (h0.2 h)]
  simp only [SecondDerivative.fderiv_fderiv_real, mul_ne_zero_iff]
  exact ⟨fun h u hu => ⟨1, ⟨hu, one_ne_zero⟩, h⟩, fun h => (h 1 one_ne_zero).choose_spec.2⟩

end Published3.Links
