/-
The factorization algebra of classical observables is unique.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.UniqueAlgebra
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Algebra

/-!
# The algebra of classical observables is unique

The differential `Q + {I, -}` of an observable is determined by the theory, so two prefactorization
algebras of the classical observables of one theory are isomorphic, by the map that is the identity
of observables.

## Main results

* `StatementNotions.IsClassicalObservablesAlgebra.exists_iso`
-/

open scoped Manifold
open TopologicalSpace BVTheory FurtherNotions FurtherNotions.PrefactorizationAlgebra

universe u

namespace StatementNotions.IsClassicalObservablesAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {F F' : PrefactorizationAlgebra.{u} ℝ M}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet T.bundle}
  {d d' : Jet T.bundle → Jet T.bundle}

/-- The differential of an observable is the one of the theory. -/
theorem differential_eq (h : IsClassicalObservablesAlgebra T F e d) {U : Opens M} {p : ℤ}
    {O : Jet T.bundle} (hO : IsClassicalObservable (U : Set M) p O) :
    d O = T.differentialOf O := by
  have := T.isManifold
  have := T.t2Space
  obtain ⟨a, rfl⟩ : O ∈ Set.range (e U p) := h.range_eq U p ▸ hO
  refine (ClassicalTheory.differentialOf_eq (?_ : IsClassicalObservable (U : Set M) (p + 1) _)
    (h.isObservableDifferential U p _ hO)).symm
  rw [← h.map_d]
  exact (h.range_eq U (p + 1)).subset (Set.mem_range_self _)

/-- **The algebra of classical observables is unique**: two prefactorization algebras of the
classical observables of a theory are isomorphic, by the map that is the identity of observables. -/
theorem exists_iso (h : IsClassicalObservablesAlgebra T F e d)
    (h' : IsClassicalObservablesAlgebra T F' e' d') :
    ∃ φ : Iso F F', ∀ U p a, e' U p ((φ.app U).hom.f p a) = e U p a :=
  h.toIsAlgebraOfElements.exists_iso h'.toIsAlgebraOfElements
    (fun _ _ _ hO => (h.differential_eq hO).trans (h'.differential_eq hO).symm)
    fun _ _ _ _ _ _ _ _ _ => rfl

end StatementNotions.IsClassicalObservablesAlgebra
