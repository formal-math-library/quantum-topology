import Canon.Geometry.Manifold.RegularValueOn
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet

/-!
# Functions with a regular zero

The proofs present surfaces in space by the smooth functions without critical zeros,
`Canon.RegularFunction`. These are the smooth functions that have `0` as a regular value in the
official sense, `Manifold.IsRegularValueOn` throughout the whole space.

## Main results

* `Published2.Links.Manifold.regularFunctionEquiv`
-/

open scoped Manifold ContDiff

namespace Published2.Links.Manifold

/-- A function on space without critical zeros has `0` as a regular value, and conversely. -/
theorem isRegularValueOn_zero_iff {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) :
    _root_.Manifold.IsRegularValueOn (𝓡 3) 𝓘(ℝ) f 0 Set.univ ↔
      ∀ x, f x = 0 → fderiv ℝ f x ≠ 0 := by
  have hs (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : Function.Surjective D ↔ D ≠ 0 := by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.surjective_iff_ne_zero, Ne, Ne,
      ← ContinuousLinearMap.toLinearMap_zero, ContinuousLinearMap.coe_inj]
  refine forall_congr' fun x => ⟨fun h h0 => ?_, fun h _ h0 => ?_⟩
  · have := (h (Set.mem_univ x) h0).2
    rw [mfderiv_eq_fderiv] at this
    exact (hs _).1 this
  · refine ⟨(hf.differentiable (by simp) x).mdifferentiableAt, ?_⟩
    rw [mfderiv_eq_fderiv]
    exact (hs _).2 (h h0)

/-- **The functions without critical zeros are the smooth functions with the regular value `0`.** -/
def regularFunctionEquiv : Canon.RegularFunction ≃ {f : EuclideanSpace ℝ (Fin 3) → ℝ //
    ContDiff ℝ ∞ f ∧ _root_.Manifold.IsRegularValueOn (𝓡 3) 𝓘(ℝ) f 0 Set.univ} where
  toFun f := ⟨f.toFun, f.contDiff, (isRegularValueOn_zero_iff f.contDiff).2 f.fderiv_ne_zero⟩
  invFun f := ⟨f.1, f.2.1, (isRegularValueOn_zero_iff f.2.1).1 f.2.2⟩

end Published2.Links.Manifold
