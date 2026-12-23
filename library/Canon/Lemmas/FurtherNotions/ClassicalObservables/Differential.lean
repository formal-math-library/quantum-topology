/-
The differential of the classical observables is that of the cochains of a local L∞ algebra.
-/
import Canon.Lemmas.FurtherNotions.ClassicalObservables.LInfinity

/-!
# The differential of the classical observables

The fields of a classical theory, shifted by one, form a local L∞ algebra, and its observables are
the cochains of this algebra.

## Main results

* `FurtherNotions.ClassicalObservables.isObservableDifferential_iff`
-/

open scoped Manifold ContDiff
open BVTheory

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] [SigmaCompactSpace M]

/-- **The differential of the classical observables is the Chevalley–Eilenberg differential** of
the local L∞ algebra of the theory: `O'` is the differential of `O` exactly when it has the same
values on all test arrays as the composite of `O` with the coderivation of the brackets. -/
theorem isObservableDifferential_iff (T : ClassicalTheory n M) {U : Set M} {p : ℤ}
    {O : Jet T.bundle} (hO : IsClassicalObservable U p O) (O' : Jet T.bundle) :
    T.IsObservableDifferential O O' ↔ ∀ (m : ℕ) (w : Kernel T.bundle m), IsTestKernel w →
      O' m w = (toLInfinityTheory T).ceDifferential O m w := by
  have h := T.isObservableDifferential_observableDifferential O
  rw [← ceDifferential_toLInfinityTheory hO] at h
  exact forall₃_congr fun m w hw => by rw [h m w hw]

end FurtherNotions.ClassicalObservables
