/-
The factorization algebra of classical observables exists for every classical theory.
-/
import Canon.Lemmas.StatementNotions.ClassicalObservables.Existence
import Canon.StatementNotions.ClassicalObservablesAlgebra

/-!
# Every classical theory has its factorization algebra of observables

The differential `Q + {I, -}` is defined on all classical observables of a theory, is a derivation
and squares to zero by the master equation.  So the observables on each open set form a commutative
differential graded algebra, and together they form a factorization algebra.  Neither a gauge fixing
nor a quantisation of the theory is needed.

## Main statements

* `FurtherNotions.ClassicalObservables.isCommDGAlgebraOn`: the algebra of an open set.
* `FurtherNotions.ClassicalObservables.exists_algebra`: the factorization algebra of a theory.
-/

open TopologicalSpace BVTheory

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] (T : ClassicalTheory n M)

/-- The differential of a classical observable is `Q + {I, -}`. -/
theorem differentialOf_eq {U : Opens M} {p : ℤ} {O : Jet T.bundle}
    (hO : IsClassicalObservable (U : Set M) p O) :
    T.differentialOf O = T.observableDifferential O :=
  have := T.isManifold
  have := T.t2Space
  ClassicalTheory.differentialOf_eq
    ((StatementNotions.ClassicalObservables.isCommDGAlgebraOn T U).d_mem p O hO)
    (T.isObservableDifferential_observableDifferential O)

/-- The differential of a classical observable is the one that the theory asks for. -/
theorem isObservableDifferential_differentialOf {U : Opens M} {p : ℤ} {O : Jet T.bundle}
    (hO : IsClassicalObservable (U : Set M) p O) :
    T.IsObservableDifferential O (T.differentialOf O) := by
  rw [differentialOf_eq T hO]
  exact T.isObservableDifferential_observableDifferential O

/-- **The classical observables on an open set form a commutative differential graded algebra**
with the differential `Q + {I, -}`. -/
theorem isCommDGAlgebraOn (U : Opens M) :
    IsCommDGAlgebraOn ℝ (fun p => {O | IsClassicalObservable (U : Set M) p O})
      (observableOne T.bundle) observableMul T.differentialOf :=
  have hT := StatementNotions.ClassicalObservables.isCommDGAlgebraOn T U
  { hT with
    d_mem := fun p a ha => by
      rw [differentialOf_eq T ha]
      exact hT.d_mem p a ha
    d_add := fun p a ha b hb => by
      rw [differentialOf_eq T (hT.add_mem p a ha b hb), differentialOf_eq T ha,
        differentialOf_eq T hb, hT.d_add p a ha b hb]
    d_smul := fun p c a ha => by
      rw [differentialOf_eq T (hT.smul_mem p c a ha), differentialOf_eq T ha, hT.d_smul p c a ha]
    d_d := fun p a ha => by
      rw [differentialOf_eq T ha, differentialOf_eq T (hT.d_mem p a ha), hT.d_d p a ha]
    d_mul := fun p q a ha b hb => by
      rw [differentialOf_eq T (hT.mul_mem p q a ha b hb), differentialOf_eq T ha,
        differentialOf_eq T hb, hT.d_mul p q a ha b hb] }

/-- **The classical observables of every classical theory form a factorization algebra** with the
differential `Q + {I, -}`. -/
theorem exists_algebra :
    ∃ (F : PrefactorizationAlgebra.{u} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
      StatementNotions.IsClassicalObservablesAlgebra T F e T.differentialOf ∧
        SatisfiesWeissDescent (fun U p => {O | IsClassicalObservable (U : Set M) p O} :
          Opens M → ℤ → Set (∀ k, Functional T.bundle k)) T.differentialOf := by
  have := T.isManifold
  have := T.t2Space
  have hT := isCommDGAlgebraOn T
  obtain ⟨F, e, he, -⟩ := IsCommDGAlgebraOn.exists_isAlgebraOfElements hT fun h _ _ hO => hO.mono h
  exact ⟨F, e, { he with
      isObservableDifferential := fun _ _ _ hO => isObservableDifferential_differentialOf T hO },
    T.classicalObservables_satisfiesWeissDescent _ (fun U => (hT U).d_mem)
      (fun _ _ _ hO => isObservableDifferential_differentialOf T hO)
      (fun U p O O' hO hO' => (hT U).d_add p O hO O' hO') fun U => (hT U).d_d⟩

end FurtherNotions.ClassicalObservables
