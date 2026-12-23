/-
The conjugate of a matrix representation by a diagonal matrix.
-/
import Canon.Lemmas.Hopf.FRT.DualPairing
import Canon.Lemmas.Hopf.FRT.Rescale
import Canon.Lemmas.Hopf.FRT.WordForms

/-!
# Rescaled representations

The coefficients of the conjugate `g⁻¹ ρ g` of a representation are the rescaled coefficients.

## Main results

* `Bialgebra.FRT.rescaleRep`, `Bialgebra.FRT.coordFun_rescaleRep`.
-/

open scoped TensorProduct

open Finset Matrix Coalgebra

universe u v

namespace Bialgebra.FRT

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] {g : ι → k}

section Algebra

variable {B : Type v} [Semiring B] [Algebra k B]

omit [DecidableEq ι] in
/-- Rescaling keeps products. -/
theorem rescale_mul (hg : ∀ i, g i ≠ 0) (X Y : Matrix ι ι B) :
    rescale g (X * Y) = rescale g X * rescale g Y := by
  ext i j
  simp only [rescale_apply, Matrix.mul_apply, smul_sum, smul_mul_smul_comm]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  have := hg l
  field_simp

omit [Fintype ι] in
/-- Rescaling keeps the identity. -/
theorem rescale_one (hg : ∀ i, g i ≠ 0) : rescale g (1 : Matrix ι ι B) = 1 := by
  ext i j
  rw [rescale_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.one_apply_eq, inv_mul_cancel₀ (hg i), one_smul]
  · rw [Matrix.one_apply_ne h, smul_zero]

end Algebra

variable {U : Type v} [Ring U] [Bialgebra k U] (hg : ∀ i, g i ≠ 0) (ρ : U →ₐ[k] Matrix ι ι k)

/-- The representation `g⁻¹ ρ g`. -/
noncomputable def rescaleRep : U →ₐ[k] Matrix ι ι k :=
  AlgHom.ofLinearMap
    { toFun := fun x => rescale g (ρ x)
      map_add' := fun x y => by ext i j; simp [rescale_apply, mul_add]
      map_smul' := fun c x => by ext i j; simp [rescale_apply]; ring }
    (by simp [rescale_one hg]) fun x y => by simp [rescale_mul hg]

/-- The rescaled representation rescales each matrix. -/
theorem rescaleRep_apply (x : U) : rescaleRep hg ρ x = rescale g (ρ x) := rfl

/-- The coefficients of the rescaled representation are the rescaled coefficients. -/
theorem coordFun_rescaleRep : coordFun (rescaleRep hg ρ) = rescale g (coordFun ρ) := by
  ext i j x
  simp [rescaleRep_apply, rescale_apply]

end Bialgebra.FRT
