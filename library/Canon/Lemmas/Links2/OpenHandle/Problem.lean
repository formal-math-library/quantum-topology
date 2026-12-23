import Canon.Published2.OpenHandle
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The smooth end of a handle problem

Over a bounded part of the factor `ℝⁿ` a handle problem `ℝᵏ × ℝⁿ → M` is smooth outside one ball of
the factor `ℝᵏ`.

## Main statements

* `Published2.OpenHandle.IsProblem.exists_isLocalDiffeomorphAt`
-/

open Filter Metric Set Topology
open scoped Manifold ContDiff

namespace Published2.OpenHandle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k n : ℕ}
  {h : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → M}

/-- For every `R` there is an `r` for which the handle problem is smooth near all points `(x, y)`
with `r < ‖x‖` and `‖y‖ ≤ R`. -/
theorem IsProblem.exists_isLocalDiffeomorphAt (hh : IsProblem I h) (R : ℝ) :
    ∃ r : ℝ, ∀ x, r < ‖x.1‖ → ‖x.2‖ ≤ R →
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞ h x := by
  have h1 := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).mem_prod_nhdsSet_of_forall
    fun y _ => hh.eventually_isLocalDiffeomorphAt y
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h1
  rw [← cobounded_eq_cocompact] at hs
  obtain ⟨r, -, hr⟩ := hasBasis_cobounded_norm.mem_iff.1 hs
  exact ⟨r, fun x hx hy => hst ⟨hr hx.le, subset_of_mem_nhdsSet ht (by simpa using hy)⟩⟩

end Published2.OpenHandle
