import Canon.Jacobi.Wheeling
import Canon.Lemmas.Links3.Proofs.Jacobi.OpenAlgebra
import Canon.Lemmas.Links3.Proofs.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.Links3.Proofs.StrandChord.ChordSeries
import Canon.Other.Proofs.FiniteType.Wheeling.WheelsElement

/-!
# The wheels element

The proofs about finite type invariants have a wheels element in the series of open Jacobi diagrams.
It is the official one, under the isomorphism of the two algebras of open diagrams.

## Main results

* `Published3.Links.completionEquiv_exp`: the exponentials in the two completions agree.
* `Published3.Links.Jacobi.openSeriesEquiv_wheelsElement`: the wheels elements agree.
-/

noncomputable section

namespace Published3.Links

section Exp

variable {R A B : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {ℬ : ℕ → Submodule R B}
  [SetLike.GradedMonoid ℬ]

/-- The exponential of a series without constant term is the official one. -/
theorem completionEquiv_exp (e : A ≃ₐ[R] B) (h : ∀ n, (𝒜 n).map e.toLinearMap = ℬ n)
    (x : Canon.gradedCompletion 𝒜) (hx : Canon.GradedCompletion.component 0 x = 0) :
    completionEquiv e h (Canon.GradedCompletion.exp x hx) =
      GradedCompletion.exp (completionEquiv e h x) := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_completionEquiv, Canon.GradedCompletion.exp,
    Canon.GradedCompletion.component_evalSeries, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (PowerSeries.coeff_mk k fun d =>
    ∑ n ∈ Finset.range (d + 1), algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
      PowerSeries.coeff d ((completionEquiv e h x : PowerSeries B) ^ n)).symm
  rw [map_smul, ← component_completionEquiv e h, map_pow, PowerSeries.coeff_exp, one_div]
  rfl

end Exp

namespace Jacobi

open Canon.FiniteType (OpenJacobiSeries wheelsLogSeries)
open _root_.Jacobi (TangleSpace SiteKind)

/-- The isomorphism of the algebras of series of open Jacobi diagrams. -/
def openSeriesEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    OpenJacobiSeries R Unit ≃ₐ[R]
      GradedCompletion (TangleSpace.degreePart R fun _ : Unit => SiteKind.asterisk) :=
  completionEquiv (openAlgEquiv R) (map_degreePart_openAlgEquiv R)

/-- **The wheels element** is the official one. -/
theorem openSeriesEquiv_wheelsElement (k : Type*) [Field k] [CharZero k] :
    openSeriesEquiv k (Canon.FiniteType.wheelsElement k) = _root_.Jacobi.wheelsElement k := by
  refine (completionEquiv_exp ..).trans (congrArg GradedCompletion.exp ?_)
  refine GradedCompletion.ext fun n => ?_
  rw [component_completionEquiv, wheelsLogSeries, Canon.GradedCompletion.component_mk, map_smul,
    modifiedBernoulli_eq]
  exact (congrArg _ (openEquiv_wheel k n)).trans (PowerSeries.coeff_mk n fun m =>
    algebraMap ℚ k (modifiedBernoulli m) • _root_.Jacobi.wheel k m).symm

end Jacobi

end Published3.Links
