import Canon.Lemmas.FurtherNotions.CrossedProduct.SectionsStar
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Star

/-!
# Families of operators modulo compact operators

## Main definitions

* `FurtherNotions.Calkin`: the star ring of norm continuous families of operators on a Hilbert space,
  modulo families of compact operators.
* `FurtherNotions.Calkin.mk`: the class of a family.
-/

noncomputable section

namespace FurtherNotions

variable (X V : Type*) [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The families of compact operators. -/
def compactFamilies : @Ideal C(X, V →L[ℂ] V) Ring.toSemiring where
  carrier := {a | ∀ x, IsCompactOperator (a x)}
  zero_mem' _ := isCompactOperator_zero
  add_mem' h h' x := (h x).add (h' x)
  smul_mem' a _ h x := (h x).clm_comp (a x)

instance : (compactFamilies X V).IsTwoSided := ⟨fun a h x => (h x).comp_clm (a x)⟩

/-- The families of operators modulo compact operators. -/
def Calkin : Type _ := C(X, V →L[ℂ] V) ⧸ compactFamilies X V

instance : Ring (Calkin X V) := inferInstanceAs (Ring (_ ⧸ _))

namespace Calkin

/-- The class of a family. -/
def mk : C(X, V →L[ℂ] V) →+* Calkin X V := Ideal.Quotient.mk _

variable {X V} {a b : C(X, V →L[ℂ] V)}

lemma mk_eq_iff : mk X V a = mk X V b ↔ ∀ x, IsCompactOperator (a x - b x : V →L[ℂ] V) :=
  Ideal.Quotient.eq

lemma mk_eq_zero_iff : mk X V a = 0 ↔ ∀ x, IsCompactOperator (a x) :=
  Ideal.Quotient.eq_zero_iff_mem

lemma mk_surjective : Function.Surjective (mk X V) := Ideal.Quotient.mk_surjective

variable [CompleteSpace V]

/-- The adjoints as a homomorphism to the opposite ring. -/
def starHom : Calkin X V →+* (Calkin X V)ᵐᵒᵖ :=
  Ideal.Quotient.lift (compactFamilies X V)
    ((mk X V).op.comp (starRingEquiv (R := C(X, V →L[ℂ] V)) : _ →+* _))
    fun a ha => by
      have h : mk X V (star a) = 0 :=
        mk_eq_zero_iff.2 fun x => CrossedProduct.isCompactOperator_star (ha x)
      exact congrArg MulOpposite.op h

instance : StarRing (Calkin X V) where
  star a := (starHom a).unop
  star_involutive a := by
    obtain ⟨a, rfl⟩ := mk_surjective a
    exact congrArg (mk X V) (star_star a)
  star_mul a b := by simp
  star_add a b := by simp

lemma mk_star (a : C(X, V →L[ℂ] V)) : mk X V (star a) = star (mk X V a) := rfl

end Calkin

end FurtherNotions
