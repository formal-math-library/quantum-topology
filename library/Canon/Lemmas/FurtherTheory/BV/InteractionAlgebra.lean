/-
The factorization algebra of classical observables for an interaction that is local over every
compact set.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfElements
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FurtherTheory.BV.InteractionDifferential
import Canon.Lemmas.FurtherNotions.CompletedDescent.ClassicalDescent

/-!
# The algebra of classical observables for an interaction

With the differential `Q + {S, -}` of an interaction `S` for the fields of a theory, local over
every compact set, the classical observables are the elements of a prefactorization algebra with
descent for Weiss covers.

## Main results

* `BVTheory.ClassicalTheory.IsClassicalInteraction.exists_isAlgebraOfElements`: the algebra.
-/

open scoped Manifold ContDiff
open TopologicalSpace FurtherNotions.PrefactorizationAlgebra

universe u

namespace BVTheory.ClassicalTheory.IsClassicalInteraction

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M}
  {S : Jet T.bundle} (hS : T.IsClassicalInteraction S)
include hS

omit [BorelSpace M] in
/-- In each degree the differential looks at the coefficients of at most that degree. -/
theorem differentialWith_congr {x y : Jet T.bundle} (hx : ∀ j, IsDistribution (x j))
    (hy : ∀ j, IsDistribution (y j)) {k : ℕ} (h : ∀ j ≤ k, x j = y j) :
    T.differentialWith S x k = T.differentialWith S y k := by
  have := T.borelSpace
  refine onSmooth_congr fun w _ => ?_
  rw [h k le_rfl, bracketId_congr_right T.isSmoothPositiveDensity _ (hS.eq_zero 1 (by norm_num))
    hx hy h]

/-- **The classical observables form a factorization algebra** with the differential
`Q + {S, -}`. -/
theorem exists_isAlgebraOfElements :
    ∃ (F : PrefactorizationAlgebra.{u} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
      F.IsAlgebraOfElements e (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O})
          (observableOne T.bundle) observableMul (T.differentialWith S) ∧
        SatisfiesCompletedWeissDescent F fun k U p => {a | ∀ j < k, e U p a j = 0} := by
  obtain ⟨F, e, he, -⟩ := IsCommDGAlgebraOn.exists_isAlgebraOfElements hS.isCommDGAlgebraOn
    fun h _ _ hO => hO.mono h
  exact ⟨F, e, he, satisfiesCompletedWeissDescent_classicalObservables he fun _ _ _ _ hO hO' _ =>
    hS.differentialWith_congr hO.isDistribution hO'.isDistribution⟩

end BVTheory.ClassicalTheory.IsClassicalInteraction
