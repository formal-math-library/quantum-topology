/-
Low critical points of a multiple of a function.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Basic

/-!
# Low critical points of a multiple

A positive factor keeps the low critical points of a function on a three-manifold.

## Main results

* `FurtherProofs.SmallFacts.isLowCritical_const_mul_iff`: the low critical points of a multiple.
-/

open Canon
open scoped Manifold

namespace FurtherProofs.SmallFacts

/-- A positive factor does not change the low critical points. -/
theorem isLowCritical_const_mul_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) {c : ℝ} (hc : 0 < c) :
    IsLowCritical (fun z => c * f z) x ↔ IsLowCritical f x := by
  refine and_congr (by simpa using isCriticalPoint_affine_iff hf 0 hc.ne')
    (exists_congr fun L => forall₂_congr fun v _ => ?_)
  have e : chartHessian (𝓡 3) (fun z => c * f z) x = c • chartHessian (𝓡 3) f x := by
    have e' : fderiv ℝ ((fun z => c * f z) ∘ (extChartAt (𝓡 3) x).symm) =
        c • fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) := fderiv_const_smul_field (𝕜 := ℝ) c
    rw [chartHessian, chartHessian, e']
    exact congrFun (fderiv_const_smul_field (f := fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm)) c) _
  rw [e]
  exact mul_pos_iff_of_pos_left hc

end FurtherProofs.SmallFacts
