/-
Conjugation of a matrix of generators by an invertible diagonal matrix.
-/
import Canon.Lemmas.Hopf.FRT.Intertwiner
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diagonal rescaling of a matrix of generators

For a function `g` without zeros, `rescale g X` is `g⁻¹ X g`. Its tensor powers are the rescaled
tensor powers of `X`, so a scalar matrix intertwines it exactly when the rescaled scalar matrix
intertwines `X`.

## Main results

* `Bialgebra.FRT.wordMatrix_rescale`.
-/

open Finset Matrix

universe u v

namespace Bialgebra.FRT

variable {k : Type u} [Field k] {ι : Type} {B : Type v} [Semiring B] [Algebra k B]

/-- The conjugate `g⁻¹ X g` of a matrix by a diagonal one. -/
def rescale (g : ι → k) (X : Matrix ι ι B) : Matrix ι ι B :=
  Matrix.of fun i j => ((g i)⁻¹ * g j) • X i j

/-- The entries of a rescaled matrix. -/
theorem rescale_apply (g : ι → k) (X : Matrix ι ι B) (i j : ι) :
    rescale g X i j = ((g i)⁻¹ * g j) • X i j := rfl

/-- A homomorphism commutes with rescaling. -/
theorem map_rescale {C : Type*} [Semiring C] [Algebra k C] (g : ι → k) (X : Matrix ι ι B)
    (f : B →ₐ[k] C) : (rescale g X).map f = rescale g (X.map f) := by
  ext i j
  simp [rescale_apply]

/-- Rescaling by the inverse function undoes rescaling. -/
theorem rescale_inv_rescale {g : ι → k} (hg : ∀ i, g i ≠ 0) (X : Matrix ι ι B) :
    rescale (fun i => (g i)⁻¹) (rescale g X) = X := by
  ext i j
  have := hg i
  have := hg j
  simp only [rescale_apply, smul_smul]
  rw [show ((g i)⁻¹)⁻¹ * (g j)⁻¹ * ((g i)⁻¹ * g j) = 1 by field_simp, one_smul]

/-- Rescaling undoes rescaling by the inverse function. -/
theorem rescale_rescale_inv {g : ι → k} (hg : ∀ i, g i ≠ 0) (X : Matrix ι ι B) :
    rescale g (rescale (fun i => (g i)⁻¹) X) = X := by
  simpa using rescale_inv_rescale (g := fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)) X

/-- The tensor powers of a rescaled matrix. -/
theorem wordMatrix_rescale (g : ι → k) (X : Matrix ι ι B) : ∀ {a : ℕ} (I J : Fin a → ι),
    wordMatrix (rescale g X) a I J = ((∏ p, g (I p))⁻¹ * ∏ p, g (J p)) • wordMatrix X a I J := by
  intro a
  induction a with
  | zero => intro I J; simp
  | succ a ih =>
    intro I J
    have h := ih (I ∘ Fin.succ) (J ∘ Fin.succ)
    simp only [wordMatrix_apply, Function.comp_apply] at h ⊢
    rw [List.ofFn_succ, List.prod_cons, h, List.ofFn_succ, List.prod_cons, rescale_apply,
      smul_mul_smul_comm, Fin.prod_univ_succ, Fin.prod_univ_succ, mul_inv]
    congr 1
    ring

variable [Fintype ι]

end Bialgebra.FRT
