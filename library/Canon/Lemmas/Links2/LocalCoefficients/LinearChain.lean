import Canon.Published2.LocalCoefficients.Chains
import Canon.Published2.Subdivision.LinearChain

/-!
# Linear chains of the standard simplex as operators on chains with local coefficients

A linear chain of the standard simplex `Δⁿ` is carried along every singular `n`-simplex of a space,
and the coefficients are transported to the vertices of its simplices.

## Main definitions

* `Published2.LocalCoefficients.alongChain L c`: the operator on chains with coefficients in `L`
  given by the linear chain `c` of the standard simplex.
-/

universe u v w

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The operator on chains with local coefficients given by a linear chain `c` of the standard
simplex.  It carries `c` along every singular simplex `σ`, as `σ_♯ c`, and transports the
coefficient of `σ` to the vertex `0` of each simplex of `σ_♯ c`. -/
def alongChain {n m : ℕ} : LinearChain (stdSimplex ℝ (Fin (n + 1))) m →ₗ[ℤ]
    Chain L n →ₗ[R] Chain L m :=
  Finsupp.linearCombination ℤ fun w =>
    along L (LinearChain.simplex (convex_stdSimplex ℝ (Fin (n + 1))) w)

/-- The operator given by a single linear simplex. -/
theorem alongChain_single {n m : ℕ} (w : Fin (m + 1) → stdSimplex ℝ (Fin (n + 1))) :
    alongChain L (Finsupp.single w 1) = along L (LinearChain.simplex (convex_stdSimplex ℝ _) w) := by
  rw [alongChain, Finsupp.linearCombination_single, one_smul]

end Published2.LocalCoefficients
