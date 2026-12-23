import Canon.Lemmas.Links.Proofs.FiniteType.DegreeCompletion
import Canon.Other.Proofs.FiniteType.GradedCompletion
import Canon.RingTheory.GradedCompletionExp

/-!
# The two logarithms in a graded completion

`Canon.GradedCompletion.log` evaluates the power series of the logarithm at `x - 1`, for a series
`x` with constant term one; `GradedCompletion.log` sums the same series degree by degree. They
agree.

## Main result

* `Published.Links.GradedCompletion.log_eq`
-/

namespace Published.Links.GradedCompletion

open DegreeCompletion

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- **The two logarithms agree.** For every series `x` with constant term one, the domain of
`Canon.GradedCompletion.log`, its logarithm in that sense is its logarithm in the sense of
`GradedCompletion.log`. -/
theorem log_eq (x : Canon.gradedCompletion 𝒜) (hx : Canon.GradedCompletion.component 0 x = 1) :
    equiv 𝒜 (Canon.GradedCompletion.log x hx) = GradedCompletion.log (equiv 𝒜 x) := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  rw [GradedCompletion.log, PowerSeries.coeff_mk, coe_equiv, coe_equiv]
  change Canon.GradedCompletion.component d (Canon.GradedCompletion.log x hx) = _
  rw [Canon.GradedCompletion.log, Canon.GradedCompletion.component_evalSeries,
    Finset.sum_range_succ', PowerSeries.coeff_mk, if_pos rfl, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mk, if_neg k.succ_ne_zero, Nat.cast_succ, pow_add _ k 2]
  simp [Canon.GradedCompletion.component]

end Published.Links.GradedCompletion
