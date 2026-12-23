/-
An animated algebra whose components are not the degree zero part of its model.
-/
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator

/-!
# Components of an acyclic algebra

The dual numbers over `ℚ` with `ε` in degree one and `dε = 1` have `ℚ` in degree zero and no
homology.  The components of their animated algebra form the zero algebra, while the components
for the closed `ε` are `ℚ`.

## Main results

* `FurtherTheory.HomotopyAlgebra.subsingleton_piZero_acyclicOdd`: the components are zero.
* `FurtherTheory.HomotopyAlgebra.bijective_algebraMap_piZero_closedOdd`: they are `ℚ` for
  closed `ε`.
-/

noncomputable section

namespace FurtherTheory.HomotopyAlgebra

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.DGExamples CommDGAlgCat
  animatedAlgebras

/-- The dual numbers with `dε = 1` are semifree: the monomials do not see the differential. -/
theorem isSemifree_acyclicOdd : IsSemifree oddDual :=
  isSemifree_closedOddDual

/-- The vertex of the dual numbers with `dε = 1` among semifree algebras. -/
def acyclicOddAlgebra : (DGAlgebra ℚ) _⦋0⦌ :=
  CoherentNerve.ofOrderFunctor ((Functor.const (ULift.{0} (Fin 1))).obj
    (show (semifreeAlgebras ℚ).Obj from ⟨oddDual, isSemifree_acyclicOdd⟩))

/-- The animated algebra of the dual numbers with `dε = 1`. -/
def acyclicOddVertex : (animatedAlgebras ℚ) _⦋0⦌ :=
  (toAnimated ℚ).app (op ⦋0⦌) acyclicOddAlgebra

/-- Every element of degree zero is `0` among the components. -/
theorem subsingleton_piZero_acyclicOdd :
    Subsingleton ((piZeroChain acyclicOddVertex).obj (0 : Fin 1)) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨a, rfl⟩ := surjective_piZeroClass acyclicOddAlgebra (0 : Fin 1) c
  obtain ⟨q, hq⟩ := a.2.1
  refine (piZeroClass_eq_zero_iff acyclicOddAlgebra (0 : Fin 1) a).2
    ⟨(TrivSqZeroExt.inr q : DualNumber ℚ), mem_oddGrading_one.2 (TrivSqZeroExt.fst_inr ..), ?_⟩
  refine (oddDifferential_apply _).trans (Eq.trans ?_ hq)
  rw [TrivSqZeroExt.snd_inr, Algebra.linearMap_apply, TrivSqZeroExt.algebraMap_eq_inl]

/-- For the closed `ε` the components are `ℚ`: its class does not enter them. -/
theorem bijective_algebraMap_piZero_closedOdd :
    Function.Bijective (algebraMap ℚ ((piZeroChain closedOddVertex).obj (0 : Fin 1))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun c => ?_⟩
  · have h : piZeroClass closedOddAlgebra (0 : Fin 1)
        (algebraMap ℚ (zeroCycles closedOddDual) q) = 0 :=
      ((piZeroClass closedOddAlgebra (0 : Fin 1)).commutes q).trans hq
    obtain ⟨b, -, hb⟩ := (piZeroClass_eq_zero_iff closedOddAlgebra (0 : Fin 1) _).1 h
    exact (congrArg TrivSqZeroExt.fst hb).symm
  · obtain ⟨a, rfl⟩ := surjective_piZeroClass closedOddAlgebra (0 : Fin 1) c
    obtain ⟨q, hq⟩ := a.2.1
    exact ⟨q, ((piZeroClass closedOddAlgebra (0 : Fin 1)).commutes q).symm.trans
      (congrArg (piZeroClass closedOddAlgebra (0 : Fin 1))
        (Subtype.ext hq : algebraMap ℚ (zeroCycles closedOddDual) q = a))⟩

end FurtherTheory.HomotopyAlgebra

end
