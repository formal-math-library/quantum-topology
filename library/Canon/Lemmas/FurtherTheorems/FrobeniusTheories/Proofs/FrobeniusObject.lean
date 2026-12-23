/-
The Calabi–Yau object of a separable symmetric Frobenius algebra.
-/
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Proofs.FormCompatible
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Proofs.SeparableAdjoints
import Canon.Morita.Frob

/-!
# The Calabi–Yau object of a separable symmetric Frobenius algebra

A separable algebra that is finite and projective over the ground ring is fully dualizable in the
Morita bicategory, and a symmetric Frobenius form on it trivialises the Serre automorphism.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.calabiYauObject X`: the Calabi–Yau object of the separable
  symmetric Frobenius algebra `X`.

## Main statements

* `FurtherTheorems.FrobeniusTheories.isFullyDualizableObject_of_isSeparableAlgebra`
* `FurtherTheorems.FrobeniusTheories.form_calabiYauObject`
-/

universe u

open CategoryTheory Bicategory SymMonBicat MulOpposite Morita Morita.Alg2 Morita.Bimodule
open CobordismGeneral.Algebras
open scoped TensorProduct

noncomputable section

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

variable (k) in
/-- The ground ring is a separable algebra. -/
theorem isSeparableAlgebra_self : Frobenius.IsSeparableAlgebra k k :=
  ⟨1 ⊗ₜ[k] 1, fun w => by simpa using TensorProduct.smul_tmul w (1 : k) (1 : k), by simp⟩

/-- A separable algebra that is finite and projective over the ground ring is fully dualizable. -/
theorem isFullyDualizableObject_of_isSeparableAlgebra {A : Alg2.{u} k} [Module.Finite k A.carrier]
    [Module.Projective k A.carrier] (h : Frobenius.IsSeparableAlgebra k A.carrier) :
    (symMonBicat k).monoidal.IsFullyDualizableObject A := by
  have h' := isSeparableAlgebra_op h
  have : Module.Finite k A.carrierᵐᵒᵖ := .equiv (opLinearEquiv k)
  have : Module.Projective k A.carrierᵐᵒᵖ := .of_equiv (opLinearEquiv k)
  have : Module.Finite k (stdEv A).carrier := ‹Module.Finite k A.carrier›
  have : Module.Projective k (stdEv A).carrier := ‹Module.Projective k A.carrier›
  have : Module.Finite k (stdCoev A).carrier := ‹Module.Finite k A.carrier›
  have : Module.Projective k (stdCoev A).carrier := ‹Module.Projective k A.carrier›
  refine ⟨stdPair A, rfl, ?_, ?_⟩
  · exact hasAllAdjoints_of_isSeparableAlgebra (A := tensorObj A (opAlg A)) (B := of k k)
      (h.tensorProduct h') (isSeparableAlgebra_self k) (stdEv A)
  · exact hasAllAdjoints_of_isSeparableAlgebra (A := of k k) (B := tensorObj (opAlg A) A)
      (isSeparableAlgebra_self k) (h'.tensorProduct h) (stdCoev A)

/-- The algebra of a symmetric Frobenius algebra with a separable algebra is fully dualizable. -/
theorem isFullyDualizableObject (X : Frob k) :
    (symMonBicat k).monoidal.IsFullyDualizableObject X.A :=
  have h := X.frobenius.frobenius.snakeRelations
  have := h.finite
  have := h.projective
  isFullyDualizableObject_of_isSeparableAlgebra X.separable

/-- The pairing of the evaluation of a separable symmetric Frobenius algebra with a right
adjoint. -/
def evPairing (X : Frob k) :
    AdjointPairing (stdEv X.A) (exists_adjointPairing (isFullyDualizableObject X)).choose :=
  (exists_adjointPairing (isFullyDualizableObject X)).choose_spec.some

/-- The Calabi–Yau object of a separable symmetric Frobenius algebra: the trivialisation of the
Serre automorphism has the Frobenius form as its form. -/
def calabiYauObject (X : Frob k) : (symMonBicat k).CalabiYauObject :=
  stdObject (evPairing X) (isFullyDualizableObject X)
    (trivOfForm (evPairing X) X.frobenius.frobenius.snakeRelations.bijective X.frobenius.symmetric)

theorem form_calabiYauObject (X : Frob k) : form (calabiYauObject X) = X.form :=
  trivForm_trivOfForm (evPairing X) _ X.frobenius.symmetric

end FurtherTheorems.FrobeniusTheories
