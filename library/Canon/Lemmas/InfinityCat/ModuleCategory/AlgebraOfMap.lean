import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.Lemmas.InfinityCat.OperadAlgebraVertices

/-!
# Associative algebras on the intervals

A map of operads from the associative ∞-operad to a symmetric monoidal infinity-category is an
associative algebra.  Its composite with the cut functor is an algebra over `N(Δᵒᵖ)`.  For a
commutative algebra this is the composite with the cut functor to the pointed finite sets.

## Main results

* `FurtherTheory.exists_algebraSection_eq`: maps of operads as commutative algebras.
* `FurtherTheory.isOperadMap_underlyingAssociative`: commutative algebras are associative.
* `FurtherTheory.eq_onIntervals`: an associative algebra on the intervals.
-/

universe u

open CategoryTheory SSet Simplicial Limits InfinityCat

namespace FurtherTheory

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A map of operads from the pointed finite sets is a commutative algebra. -/
theorem exists_algebraSection_eq {O : NFin.{u} ⟶ V} (hO : IsOperadMap (𝟙 _) q O) :
    ∃ H : (commutativeAlgebras q) _⦋0⦌, algebraSection q H = O :=
  ⟨⟨_, homVertexEquiv_mem_operadAlgebras.2 hO⟩, (homVertexEquiv _ _).symm_apply_apply O⟩

section Underlying

variable (H : (commutativeAlgebras q) _⦋0⦌)

/-- **A commutative algebra is an associative one.** -/
theorem isOperadMap_underlyingAssociative :
    IsOperadMap AssociativeCut.forgetMap q (underlyingAssociative q H) :=
  have h := isOperadMap_algebraSection q H
  ⟨congrArg (AssociativeCut.forgetMap ≫ ·) h.1, fun _ he => h.2 _ ⟨he.1, isCoCartesianEdge_id _⟩⟩

/-- On the intervals it is the composite with the cut functor. -/
theorem cutNerve_comp_underlyingAssociative :
    AssociativeCut.simplexMap ≫ cutNerve ≫ underlyingAssociative q H =
      NDelta.cut 1 ≫ algebraSection q H :=
  congrArg (· ≫ algebraSection q H) AssociativeCut.simplexMap_comp_cutNerve_comp_forgetMap

end Underlying

variable {A : assNerve.{u} ⟶ V} (hA : IsOperadMap AssociativeCut.forgetMap q A)

/-- The values of an associative algebra on the intervals. -/
theorem onIntervals_comp_fst : (onIntervals hA).1 ≫ pullback.fst _ _ =
    AssociativeCut.simplexMap ≫ cutNerve ≫ A :=
  pullback.lift_fst _ _ _

/-- **An associative algebra on the intervals** is determined by its values. -/
theorem eq_onIntervals {a : {a : NDelta.{u} 1 ⟶ associativeMonoidalTotal q //
      IsDeltaAlg (𝟙 _) (associativeMonoidal q) a}}
    (ha : a.1 ≫ pullback.fst _ _ = AssociativeCut.simplexMap ≫ cutNerve ≫ A) :
    a = onIntervals hA :=
  Subtype.ext (pullback.hom_ext (ha.trans (onIntervals_comp_fst hA).symm)
    (a.2.1.trans (onIntervals hA).2.1.symm))

end FurtherTheory
