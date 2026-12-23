/-
Derivations of the linear forms on a bialgebra, and on the enveloping algebra of `𝔰𝔩₂`.
-/
import Canon.ChainFactorization.ClassicalFunctions
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples
import Mathlib.RingTheory.Derivation.Basic

/-!
# Linear forms on `U(𝔰𝔩₂)`

Multiplication by a primitive element of a cocommutative bialgebra, on the left or on the right, is
the transpose of a derivation of the convolution algebra of linear forms.  For `U(𝔰𝔩₂)` these
derivations permute the entries of the defining representation.

## Main definitions

* `FurtherNotions.SpecialLinearTwo.rightD`, `FurtherNotions.SpecialLinearTwo.leftD`: the derivations.
* `FurtherNotions.SpecialLinearTwo.stdForm`: the entries as linear forms.
-/

noncomputable section

open TensorProduct WithConv QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization

namespace FurtherNotions.SpecialLinearTwo

section Derivation

variable {k A : Type*} [Field k] [Ring A] [Bialgebra k A]

variable (k A) in
/-- The value of a linear form at one, a map of algebras. -/
def atOne : WithConv (A →ₗ[k] k) →ₐ[k] k :=
  AlgHom.ofLinearMap
    { toFun := fun c => c.ofConv 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      change algebraMap k k (Coalgebra.counit (1 : A)) = 1
      rw [Bialgebra.counit_one, map_one]) fun c c' => by
      change LinearMap.mul' k k (TensorProduct.map c.ofConv c'.ofConv (Coalgebra.comul 1)) = _
      rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
      rfl

theorem atOne_apply (c : WithConv (A →ₗ[k] k)) : atOne k A c = c.ofConv 1 :=
  rfl

/-- The transpose of a coderivation of a bialgebra, a derivation of its linear forms. -/
def transposeDerivation [Coalgebra.IsCocomm k A] (δ : A →ₗ[k] A)
    (hδ : ∀ x, Coalgebra.comul (R := k) (δ x) =
      (δ.rTensor A + δ.lTensor A) (Coalgebra.comul x)) :
    Derivation k (WithConv (A →ₗ[k] k)) (WithConv (A →ₗ[k] k)) :=
  Derivation.mk'
    { toFun := fun c => toConv (c.ofConv ∘ₗ δ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun c c' => WithConv.ext (LinearMap.ext fun x => by
      have h (z : A ⊗[k] A) : LinearMap.mul' k k (TensorProduct.map c.ofConv c'.ofConv
          ((δ.rTensor A + δ.lTensor A) z)) =
          LinearMap.mul' k k (TensorProduct.map c.ofConv (c'.ofConv ∘ₗ δ) z) +
            LinearMap.mul' k k (TensorProduct.map c'.ofConv (c.ofConv ∘ₗ δ)
              (TensorProduct.comm k A A z)) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]; ring
        | tmul a b => simp; ring
      have h' := h (Coalgebra.comul x)
      rw [← hδ, Coalgebra.comm_comul] at h'
      exact h')

/-- Multiplication by a primitive element on the right is a coderivation. -/
theorem comul_mulRight {y : A} (hy : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y) (x : A) :
    Coalgebra.comul (R := k) (LinearMap.mulRight k y x) = ((LinearMap.mulRight k y).rTensor A +
      (LinearMap.mulRight k y).lTensor A) (Coalgebra.comul x) := by
  rw [LinearMap.mulRight_apply, Bialgebra.comul_mul, hy]
  induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul, ha, hb, map_add]
  | tmul a b => simp [mul_add]

/-- Multiplication by a primitive element on the left is a coderivation. -/
theorem comul_mulLeft {y : A} (hy : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y) (x : A) :
    Coalgebra.comul (R := k) (LinearMap.mulLeft k y x) = ((LinearMap.mulLeft k y).rTensor A +
      (LinearMap.mulLeft k y).lTensor A) (Coalgebra.comul x) := by
  rw [LinearMap.mulLeft_apply, Bialgebra.comul_mul, hy]
  induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add, ha, hb, map_add]
  | tmul a b => simp [add_mul]

end Derivation

attribute [local instance] envelopingAlgebra_isCocomm

/-- The linear forms on `U(𝔰𝔩₂)`. -/
abbrev Forms : Type := WithConv (sl2.envelopingAlgebra ℂ →ₗ[ℂ] ℂ)

/-- The derivation `c ↦ (x ↦ c (x y))` of the linear forms, for `y` in the Lie algebra. -/
def rightD (y : sl2.lieAlgebra ℂ) : Derivation ℂ Forms Forms :=
  transposeDerivation _ (comul_mulRight (comul_ι sl2 ℂ y))

/-- The derivation `c ↦ (x ↦ c (y x))` of the linear forms, for `y` in the Lie algebra. -/
def leftD (y : sl2.lieAlgebra ℂ) : Derivation ℂ Forms Forms :=
  transposeDerivation _ (comul_mulLeft (comul_ι sl2 ℂ y))

theorem rightD_apply (y : sl2.lieAlgebra ℂ) (c : Forms) (x : sl2.envelopingAlgebra ℂ) :
    (rightD y c).ofConv x = c.ofConv (x * ι sl2 ℂ y) :=
  rfl

theorem leftD_apply (y : sl2.lieAlgebra ℂ) (c : Forms) (x : sl2.envelopingAlgebra ℂ) :
    (leftD y c).ofConv x = c.ofConv (ι sl2 ℂ y * x) :=
  rfl

/-- The entries of the defining representation as linear forms. -/
def stdForm (i j : Fin 2) : Forms :=
  toConv ((LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
    (sl2StdRep ℂ).toLinearMap.flip (Pi.single j 1))

theorem stdForm_apply (i j : Fin 2) (x : sl2.envelopingAlgebra ℂ) :
    (stdForm i j).ofConv x = sl2StdRep ℂ x (Pi.single j 1) i :=
  rfl

/-- Translation on the right multiplies the matrix of the entries on the right. -/
theorem rightD_stdForm (y : sl2.lieAlgebra ℂ) (i j : Fin 2) :
    rightD y (stdForm i j) = ∑ l, lieAlgebra.sl2Rep ℂ y l j • stdForm i l := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  have h : (lieAlgebra.sl2Rep ℂ y).mulVec (Pi.single j 1) =
      ∑ l, lieAlgebra.sl2Rep ℂ y l j • (Pi.single l 1 : Fin 2 → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [rightD_apply, stdForm_apply, map_mul, Module.End.mul_apply, sl2StdRep_ι, h]
  simp [stdForm_apply]

/-- Translation on the left multiplies the matrix of the entries on the left. -/
theorem leftD_stdForm (y : sl2.lieAlgebra ℂ) (i j : Fin 2) :
    leftD y (stdForm i j) = ∑ l, lieAlgebra.sl2Rep ℂ y i l • stdForm l j := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  rw [leftD_apply, stdForm_apply, map_mul, Module.End.mul_apply, sl2StdRep_ι]
  simp [stdForm_apply, Matrix.mulVec, dotProduct]

end FurtherNotions.SpecialLinearTwo

end
