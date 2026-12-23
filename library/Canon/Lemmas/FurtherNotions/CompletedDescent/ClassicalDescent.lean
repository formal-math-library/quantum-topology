/-
Classical observables satisfy descent for Weiss covers with completed direct sums.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.Cech
import Canon.Lemmas.FurtherNotions.CompletedDescent.Classical
import Canon.Lemmas.FurtherNotions.CompletedDescent.Truncated

/-!
# Descent for classical observables with completed direct sums

The differential of the classical observables does not lower the polynomial degree, so those without
coefficients below a degree satisfy descent as all do, and the observables form a factorization
algebra with values in complete filtered complexes.

* `FurtherNotions.PrefactorizationAlgebra.satisfiesCompletedWeissDescent_classicalObservables`: for a
  classical theory.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace BVTheory

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {F : PrefactorizationAlgebra.{u} ℝ M}

variable {E : FieldBundle n M} {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet E} {d : Jet E → Jet E}
  (hF : F.IsAlgebraOfElements e
    (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O}) (observableOne E)
    observableMul d)
  (hd : ∀ (U : Opens M) (p : ℤ) (O O' : Jet E), IsClassicalObservable (U : Set M) p O →
    IsClassicalObservable (U : Set M) p O' → ∀ k, (∀ j ≤ k, O j = O' j) → d O k = d O' k)
include hF hd

/-- The classical observables without coefficients of low degree satisfy descent, for a differential
that looks, in each degree, at the coefficients of at most that degree. -/
theorem satisfiesSeriesDescent_classicalObservables (k : ℕ) :
    SatisfiesSeriesDescent (P := fun k => Functional E k)
      (fun (U : Opens M) p =>
        {O ∈ {O | IsClassicalObservable (U : Set M) p O} | ∀ j < k, O j = 0}) d :=
  satisfiesSeriesDescent_truncated
    (isLocallyFiniteComplex_observables (fun _ _ _ hO => hF.d_mem hO) hd
      (fun _ _ _ _ hO hO' => hF.d_add hO hO') fun _ _ _ hO => hF.d_d hO)
    (fun _ _ _ => isClassicalObservable_iff_coeff)
    (fun _ _ _ hV _ _ => isStablePiece_observableTerms.cech_exact hV)
    fun _ _ _ hO h _ hj => classicalDifferential_eq_zero hF hd hO h hj

/-- **The classical observables satisfy descent** with completed direct sums, for such a
differential. -/
theorem satisfiesCompletedWeissDescent_classicalObservables :
    SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0} :=
  satisfiesCompletedWeissDescent_of_elements (P := fun k => Functional E k)
    (wt := fun j => j) (isCompleteFiltration_classicalObservables hF hd) hF
    Set.finite_lt_nat (satisfiesSeriesDescent_classicalObservables hF hd)

end FurtherNotions.PrefactorizationAlgebra
