/-
The conditional expectations of the completion of a system of finite-dimensional algebras are the
official ones.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.TraceExpectation
import Canon.Other.Proofs.Lemmas.Subfactor.FiniteSystem.Basic

/-!
# Conditional expectations onto the algebras of a finite system

An increasing sequence of finite-dimensional star-algebras with a compatible faithful trace has a
completion, a finite von Neumann algebra that contains all of them. The map
`Canon.FiniteSystem.expect` from the completion to one of the algebras is the official conditional
expectation that preserves the trace.

## Main results

* `Published2.Links.FiniteSystemExpectation.isTraceExpectation_iff_expect`
-/

open Subfactor Canon.FiniteVonNeumannAlgebra

universe u

namespace Published2.Links.FiniteSystemExpectation

variable (S : Canon.FiniteSystem.{u}) (n : ℕ)

/-- The maps to the algebras of a finite system, followed by the embeddings, are official
trace-preserving conditional expectations of the completion. -/
theorem isTraceExpectation_expect :
    IsTraceExpectation tr (S.of n).range ⊤ fun x => S.of n (S.expect n x) where
  le := le_top
  apply_mem x _ := by
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    refine (congrArg tr (map_mul (S.of n) z (S.expect n x)).symm).trans ?_
    exact (S.tr_of n _).trans (S.tr_mul_expect n z x)
  tr_mul_comm a _ b _ := Canon.FiniteVonNeumannAlgebra.tr_mul_comm a b
  tr_star_mul_self_pos y _ hy := by
    have h := Complex.pos_iff.1 (Canon.FiniteVonNeumannAlgebra.tr_star_mul_self_pos y hy)
    exact ⟨_, h.1, Complex.ext rfl h.2.symm⟩

/-- **The conditional expectations onto the algebras of a finite system are the official ones**: a
map of the completion is a trace-preserving conditional expectation onto one of the algebras
exactly when it is `Canon.FiniteSystem.expect` followed by the embedding. -/
theorem isTraceExpectation_iff_expect {E : S.Carrier → S.Carrier} :
    IsTraceExpectation tr (S.of n).range ⊤ E ↔ ∀ x, E x = S.of n (S.expect n x) :=
  (TraceExpectation.isTraceExpectation_iff_eqOn (isTraceExpectation_expect S n)).trans
    ⟨fun h _ => h trivial, fun h x _ => h x⟩

end Published2.Links.FiniteSystemExpectation
