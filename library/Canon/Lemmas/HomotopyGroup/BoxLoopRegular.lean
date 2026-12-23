import Canon.Lemmas.HomotopyGroup.BoxLoop
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# Regular pairs

A pair `(A, q)` of a subset `A` of `ℝ^k` and a map `q : ℝ^k → ℝ^k` is regular when `q` is
differentiable with an invertible derivative at every zero of `q` in `A`: the zeros of `q` in `A`
are nondegenerate.

## Main definitions and results

* `BoxLoop.IsRegular A q`: the pair `(A, q)` is regular.
* `BoxLoop.IsRegular.mono`, `BoxLoop.IsRegular.smul`: regularity passes to subsets and to
  nonzero multiples of the map.
-/

namespace BoxLoop

variable {k : ℕ} {A A' : Set (Fin k → ℝ)} {q : (Fin k → ℝ) → Fin k → ℝ}

/-- The pair `(A, q)` is regular: at every zero of `q` in `A` the map `q` is differentiable with
a derivative of nonzero determinant. -/
def IsRegular (A : Set (Fin k → ℝ)) (q : (Fin k → ℝ) → Fin k → ℝ) : Prop :=
  ∀ z ∈ A, q z = 0 → ∃ D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ), HasFDerivAt q D z ∧ D.det ≠ 0

/-- If the pair `(A, q)` is regular, so is `(A', q)` for every subset `A'` of `A`. -/
theorem IsRegular.mono (h : IsRegular A q) (hsub : A' ⊆ A) : IsRegular A' q :=
  fun z hz hq => h z (hsub hz) hq

/-- If the pair `(A, q)` is regular, so is `(A, c • q)` for every real number `c ≠ 0`. -/
theorem IsRegular.smul (h : IsRegular A q) {c : ℝ} (hc : c ≠ 0) :
    IsRegular A fun z => c • q z := by
  intro z hz hq
  obtain ⟨D, hD, hdet⟩ := h z hz ((smul_eq_zero.1 hq).resolve_left hc)
  refine ⟨c • D, hD.const_smul c, ?_⟩
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hdet

end BoxLoop
