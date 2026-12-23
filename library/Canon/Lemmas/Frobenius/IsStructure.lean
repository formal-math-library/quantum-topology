/-
Frobenius algebra structures given by linear maps, and the class `FrobeniusAlgebra`.
-/
import Canon.Frobenius.Basic
import Canon.Frobenius.Hom
import Canon.Lemmas.Frobenius.LinearMapLaws
import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Frobenius algebra structures given by linear maps

The structure maps of an algebra with a coalgebra structure (multiplication, unit map,
comultiplication, counit) satisfy the laws `FrobeniusAlgebra.IsStructure` of a Frobenius algebra
given by linear maps exactly when the algebra is a Frobenius algebra in the sense of the class
`FrobeniusAlgebra`.

## Main results

* `FrobeniusAlgebra.IsStructure.intro` and `FrobeniusAlgebra.IsStructure.mul_assoc`, ...: the
  introduction rule and the eight laws of a Frobenius algebra structure.
* `FrobeniusAlgebra.isStructure_iff`: the equivalence.
* `FrobeniusAlgebra.isStructure`: the structure maps of a Frobenius algebra form a Frobenius
  algebra structure.
-/

open scoped TensorProduct

namespace FrobeniusAlgebra

section Maps

variable {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
  {μ : A ⊗[k] A →ₗ[k] A} {η : k →ₗ[k] A} {Δ : A →ₗ[k] A ⊗[k] A} {ε : A →ₗ[k] k}

/-- The introduction rule for Frobenius algebra structures given by linear maps, one hypothesis
for each law. -/
theorem IsStructure.intro
    (mul_assoc : μ ∘ₗ μ.rTensor A =
      μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap)
    (one_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap)
    (mul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap)
    (comul_coassoc : (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
      Δ.lTensor A ∘ₗ Δ)
    (counit_comul : ε.rTensor A ∘ₗ Δ = TensorProduct.mk k k A 1)
    (comul_counit : ε.lTensor A ∘ₗ Δ = (TensorProduct.mk k A k).flip 1)
    (comul_comp_mul_eq_rTensor : Δ ∘ₗ μ =
      μ.rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ Δ.lTensor A)
    (comul_comp_mul_eq_lTensor : Δ ∘ₗ μ =
      μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A) :
    IsStructure μ η Δ ε :=
  ⟨⟨mul_assoc, one_mul, mul_one⟩, ⟨comul_coassoc, counit_comul, comul_counit⟩,
    comul_comp_mul_eq_rTensor, comul_comp_mul_eq_lTensor⟩

variable (h : IsStructure μ η Δ ε)
include h

/-- The product of a Frobenius algebra structure is associative. -/
theorem IsStructure.mul_assoc :
    μ ∘ₗ μ.rTensor A = μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap :=
  h.1.1

/-- The unit of a Frobenius algebra structure is a left unit of the product. -/
theorem IsStructure.one_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap :=
  h.1.2.1

/-- The unit of a Frobenius algebra structure is a right unit of the product. -/
theorem IsStructure.mul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap :=
  h.1.2.2

/-- The coproduct of a Frobenius algebra structure is coassociative. -/
theorem IsStructure.comul_coassoc :
    (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ :=
  h.2.1.1

/-- The counit of a Frobenius algebra structure is a left counit of the coproduct. -/
theorem IsStructure.counit_comul : ε.rTensor A ∘ₗ Δ = TensorProduct.mk k k A 1 :=
  h.2.1.2.1

/-- The counit of a Frobenius algebra structure is a right counit of the coproduct. -/
theorem IsStructure.comul_counit : ε.lTensor A ∘ₗ Δ = (TensorProduct.mk k A k).flip 1 :=
  h.2.1.2.2

/-- The first Frobenius law of a Frobenius algebra structure. -/
theorem IsStructure.comul_comp_mul_eq_rTensor : Δ ∘ₗ μ =
    μ.rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ Δ.lTensor A :=
  h.2.2.1

/-- The second Frobenius law of a Frobenius algebra structure. -/
theorem IsStructure.comul_comp_mul_eq_lTensor : Δ ∘ₗ μ =
    μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A :=
  h.2.2.2

end Maps

variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [Coalgebra k A]

/-- The structure maps of an algebra with a coalgebra structure form a Frobenius algebra
structure exactly when the algebra is a Frobenius algebra. -/
theorem isStructure_iff :
    IsStructure (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit ↔
      FrobeniusAlgebra k A :=
  ⟨fun h => ⟨h.comul_comp_mul_eq_rTensor, h.comul_comp_mul_eq_lTensor⟩, fun _ =>
    IsStructure.intro (mul'_comp_rTensor_mul' k A) (mul'_comp_rTensor_linearMap k A)
      (mul'_comp_lTensor_linearMap k A) Coalgebra.coassoc Coalgebra.rTensor_counit_comp_comul
      Coalgebra.lTensor_counit_comp_comul comul_comp_mul_eq_rTensor comul_comp_mul_eq_lTensor⟩

/-- The multiplication, the unit map, the comultiplication and the counit of a Frobenius algebra
form a Frobenius algebra structure. -/
theorem isStructure [FrobeniusAlgebra k A] :
    IsStructure (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit :=
  (isStructure_iff k A).2 inferInstance

end FrobeniusAlgebra
