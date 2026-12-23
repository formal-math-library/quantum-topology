/-
Infinitesimal actions of point derivations on comodule algebras.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Construction

/-!
# Infinitesimal actions

A point derivation `ξ` at the counit acts on a comodule algebra by `(id ⊗ ξ) ∘ coact`.  This is
a derivation, it kills invariants and commutes with equivariant maps, and on a tensor product
it is the sum of the two actions.

## Main results

* `RightComodule.IsAlgebraCoaction.infinitesimal_mul`: the Leibniz rule.
* `RightComodule.IsAlgebraCoaction.infinitesimal_tensor_tmul`: the action on a tensor product.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

variable {k H A B : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A point derivation at the counit. -/
def IsPointDerivation (ξ : H →ₗ[k] k) : Prop :=
  ∀ a b, ξ (a * b) = counit (R := k) a * ξ b + ξ a * counit (R := k) b

/-- A point derivation kills one. -/
theorem IsPointDerivation.map_one {ξ : H →ₗ[k] k} (hξ : IsPointDerivation ξ) : ξ 1 = 0 := by
  simpa [Bialgebra.counit_one] using hξ 1 1

/-- The infinitesimal action `(id ⊗ ξ) ∘ coact`. -/
def infinitesimal (P : RightComodule k H A) (ξ : H →ₗ[k] k) : A →ₗ[k] A :=
  P.reynolds ξ

/-- The infinitesimal action at an element. -/
theorem infinitesimal_apply (P : RightComodule k H A) (ξ : H →ₗ[k] k) (a : A) :
    P.infinitesimal ξ a = TensorProduct.rid k A (ξ.lTensor A (P.coact a)) :=
  rfl

/-- The infinitesimal action kills invariants. -/
theorem infinitesimal_of_mem_invariants (P : RightComodule k H A) {ξ : H →ₗ[k] k}
    (hξ : IsPointDerivation ξ) {a : A} (ha : a ∈ P.invariants) : P.infinitesimal ξ a = 0 := by
  rw [infinitesimal_apply, mem_invariants.mp ha]
  simp [hξ.map_one]

/-- Equivariant maps commute with the infinitesimal actions. -/
theorem IsEquivariant.infinitesimal_apply {P : RightComodule k H A} {Q : RightComodule k H B}
    {f : A →ₗ[k] B} (hf : P.IsEquivariant Q f) (ξ : H →ₗ[k] k) (a : A) :
    f (P.infinitesimal ξ a) = Q.infinitesimal ξ (f a) :=
  hf.reynolds_apply ξ a

/-- The infinitesimal action of the trivial coaction is zero. -/
theorem infinitesimal_trivialAlgebra {ξ : H →ₗ[k] k} (hξ : IsPointDerivation ξ) (a : A) :
    (trivialAlgebra k H A).infinitesimal ξ a = 0 :=
  infinitesimal_of_mem_invariants _ hξ (trivialAlgebra_coact a)

namespace IsAlgebraCoaction

variable {P : RightComodule k H A} {Q : RightComodule k H B}

/-- The infinitesimal action of a point derivation obeys the Leibniz rule. -/
theorem infinitesimal_mul (hP : P.IsAlgebraCoaction) {ξ : H →ₗ[k] k} (hξ : IsPointDerivation ξ)
    (a b : A) : P.infinitesimal ξ (a * b) = P.infinitesimal ξ a * b + a * P.infinitesimal ξ b := by
  have key : ∀ u v : A ⊗[k] H, TensorProduct.rid k A (ξ.lTensor A (u * v)) =
      TensorProduct.rid k A (ξ.lTensor A u) *
          TensorProduct.rid k A ((counit (R := k) (A := H)).lTensor A v) +
        TensorProduct.rid k A ((counit (R := k) (A := H)).lTensor A u) *
          TensorProduct.rid k A (ξ.lTensor A v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
    | tmul x c =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
      | tmul y d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, hξ c d, Algebra.smul_def, map_add, map_mul]
        ring
  rw [infinitesimal_apply, hP.coact_mul, key, P.rid_lTensor_counit_coact,
    P.rid_lTensor_counit_coact]
  rfl

/-- On a tensor product the infinitesimal action is the sum of the two actions. -/
theorem infinitesimal_tensor_tmul (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    {ξ : H →ₗ[k] k} (hξ : IsPointDerivation ξ) (a : A) (b : B) :
    (hP.tensor hQ).infinitesimal ξ (a ⊗ₜ b) =
      P.infinitesimal ξ a ⊗ₜ b + a ⊗ₜ Q.infinitesimal ξ b := by
  rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul,
    (hP.isAlgebraCoaction_tensor hQ).infinitesimal_mul hξ, mul_one, one_mul]
  have hl := (hP.isEquivariant_includeLeft hQ).infinitesimal_apply ξ a
  have hr := (hP.isEquivariant_includeRight hQ).infinitesimal_apply ξ b
  simp only [AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply] at hl
  simp only [AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply] at hr
  rw [← hl, ← hr]
  simp

end IsAlgebraCoaction

end RightComodule
