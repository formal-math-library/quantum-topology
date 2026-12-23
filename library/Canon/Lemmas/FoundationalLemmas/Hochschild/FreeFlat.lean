import Canon.RingTheory.Hochschild.Graded
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Free modules are flat by equations

Over any ring, commutative or not, a module with a basis satisfies the equational criterion of
flatness: the coefficients of the `xᵢ` in the basis are the wanted scalars.  In particular every
ring is flat by equations over itself.
-/

universe u v w

open Algebra.GradedHochschildHomology

namespace FoundationalLemmas.HochschildKoszul

/-- A module with a basis is flat by equations, over any ring. -/
theorem isFlatByEquations_of_basis {R : Type u} {N : Type v} {ι : Type w} [Ring R]
    [AddCommGroup N] [Module R N] (b : Module.Basis ι R N) : IsFlatByEquations R N := by
  classical
  intro l f x h
  set s : Finset ι := Finset.univ.biUnion fun i => (b.repr (x i)).support with hs
  refine ⟨s.card, fun i j => b.repr (x i) (s.equivFin.symm j), fun j => b (s.equivFin.symm j),
    fun i => ?_, fun j => ?_⟩
  · rw [s.equivFin.symm.sum_comp (fun t : s => b.repr (x i) t • b t),
      Finset.sum_coe_sort s (fun t => b.repr (x i) t • b t)]
    conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ ?_ _ (fun t _ => zero_smul R (b t))
    exact Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)
  · have e := congrArg (fun y => b.repr y (s.equivFin.symm j : ι)) h
    simpa only [map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] using e

/-- Every ring, commutative or not, is flat by equations over itself. -/
theorem isFlatByEquations_self (R : Type u) [Ring R] : IsFlatByEquations R R :=
  isFlatByEquations_of_basis (Module.Basis.singleton PUnit.{1} R)

end FoundationalLemmas.HochschildKoszul
