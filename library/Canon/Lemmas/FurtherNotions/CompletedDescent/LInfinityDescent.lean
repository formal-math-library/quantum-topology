/-
Observables of a local L∞ algebra satisfy descent for Weiss covers with completed direct sums.
-/
import Canon.Lemmas.FieldTheory.BV.HamiltonianDifferential.Basic
import Canon.Lemmas.FurtherNotions.CompletedDescent.ClassicalDescent

/-!
# Descent for the observables of a local L∞ algebra

The differential does not lower the polynomial degree, so the observables form a factorization
algebra with values in complete filtered complexes, and so do those with smooth first derivative.

* `FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_observables`: all observables.
* `FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_smoothObservables`: those with
  smooth first derivative.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace BVTheory

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] {T : LInfinityTheory n M}
  {F : PrefactorizationAlgebra.{u} ℝ M} {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- **The observables of a local L∞ algebra satisfy descent** with completed direct sums. -/
theorem satisfiesCompletedWeissDescent_observables
    (hF : F.IsAlgebraOfElements e T.observables (observableOne T.bundle) observableMul
      T.ceDifferential) :
    SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0} :=
  satisfiesCompletedWeissDescent_classicalObservables hF fun _ _ _ _ hO hO' _ h =>
    T.ceDifferential_congr_le hO hO' h

/-- **The observables with smooth first derivative satisfy descent** with completed direct sums, for
every Hamiltonian differential. -/
theorem satisfiesCompletedWeissDescent_smoothObservables [BorelSpace M]
    {d : Jet T.bundle → Jet T.bundle} (hd : IsHamiltonianDifferential T d)
    (hF : F.IsAlgebraOfElements e T.smoothObservables (observableOne T.bundle) observableMul d) :
    SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0} :=
  satisfiesCompletedWeissDescent_of_elements (P := fun k => Functional T.bundle k)
    (wt := fun j => j)
    (isCompleteFiltration_jets hF (fun _ _ _ hO => hO.1.isDistribution)
      (fun U _ _ hO _ h _ hj => hd.eq_zero U.isOpen hO.1 h hj)
      fun _ _ _ hO => T.mem_smoothObservables_iff.2 fun k =>
        T.mem_smoothObservables_iff.1 (hO (k + 1)) k) hF Set.finite_lt_nat
    fun _ => satisfiesSeriesDescent_truncated
      (T.isLocallyFiniteComplex_smoothObservables hd.isCommDGAlgebraOn
        (fun _ _ _ hx _ hy _ h => hd.congr_le hx hy h) fun _ _ _ hO => hd.mem_smoothObservables hO)
      (fun _ _ _ => T.mem_smoothObservables_iff)
      (fun _ _ _ hV _ _ => (isStablePiece_smoothTerms T.isSmoothPositiveDensity).cech_exact hV)
      fun U _ _ hO h _ hj => hd.eq_zero U.isOpen hO.1 h hj

end FurtherNotions.PrefactorizationAlgebra
