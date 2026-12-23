/-
Lagrangian pairs of integer matrices and twists that make them non-singular.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Twists that make a Lagrangian pair non-singular

Let the rows of `P` and `Q` be the intersection numbers of the circles of an attaching system and
of a dual system with those of a third system.  As the span of the third system is Lagrangian,
`Pᵀ Q` is symmetric and `P` and `Q` have no common kernel.  Then `det (P + i Q)` is not zero, so
`det (P + N Q)` vanishes for finitely many integers `N` only: one twist makes every system of a
finite set non-singular against the new system.

## Main definitions

* `FloerTheory.GradingAgreement.IsLagrangianPair P Q`: `Pᵀ Q` is symmetric and the common kernel of
  `P` and `Q` is zero.

## Main results

* `FloerTheory.GradingAgreement.IsLagrangianPair.finite_setOf_det_eq_zero`: finitely many twists are
  singular.
-/

open Matrix Polynomial

namespace FloerTheory.GradingAgreement

variable {n : Type*} [Fintype n]

/-- The integer matrices `P` and `Q` form a Lagrangian pair: `Pᵀ Q` is symmetric and no non-zero
vector is killed by both. -/
structure IsLagrangianPair (P Q : Matrix n n ℤ) : Prop where
  /-- The span is isotropic. -/
  isSymm : (Pᵀ * Q).IsSymm
  /-- The span has full rank. -/
  eq_zero : ∀ v, P *ᵥ v = 0 → Q *ᵥ v = 0 → v = 0

namespace IsLagrangianPair

variable {P Q : Matrix n n ℤ}

/-- A Lagrangian pair read in the other order. -/
theorem symm (h : IsLagrangianPair P Q) : IsLagrangianPair Q P where
  isSymm := by
    rw [show Qᵀ * P = (Pᵀ * Q)ᵀ by rw [transpose_mul, transpose_transpose], h.isSymm.eq]
    exact h.isSymm
  eq_zero v hQ hP := h.eq_zero v hP hQ

variable [DecidableEq n]

/-- The Gram matrix of a Lagrangian pair is non-singular. -/
theorem det_gram_ne_zero (h : IsLagrangianPair P Q) : (Pᵀ * P + Qᵀ * Q).det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hd : P *ᵥ v ⬝ᵥ P *ᵥ v + Q *ᵥ v ⬝ᵥ Q *ᵥ v = 0 := by
    have := congrArg (v ⬝ᵥ ·) hv0
    simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] using this
  have h1 : 0 ≤ P *ᵥ v ⬝ᵥ P *ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 ≤ Q *ᵥ v ⬝ᵥ Q *ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact hv (h.eq_zero v (dotProduct_self_eq_zero.1 (by omega))
    (dotProduct_self_eq_zero.1 (by omega)))

/-- A Lagrangian pair read over the complex numbers is non-singular at the imaginary unit. -/
theorem det_add_I_smul_ne_zero (h : IsLagrangianPair P Q) :
    ((Int.castRingHom ℂ).mapMatrix P + Complex.I • (Int.castRingHom ℂ).mapMatrix Q).det ≠ 0 := by
  set f := (Int.castRingHom ℂ).mapMatrix (m := n)
  have hr : ∀ R : Matrix n n ℤ, (f R)ᴴ = f Rᵀ := fun R => by
    ext i j
    simp [f]
  intro h0
  refine h.det_gram_ne_zero ((Int.cast_injective (α := ℂ)) ?_)
  have hg : (f P + Complex.I • f Q)ᴴ * (f P + Complex.I • f Q) = f (Pᵀ * P + Qᵀ * Q) := by
    have e : f (Pᵀ * Q) = f (Qᵀ * P) := by
      rw [← h.isSymm.eq, transpose_mul, transpose_transpose]
    rw [conjTranspose_add, conjTranspose_smul, hr, hr, Complex.star_def, Complex.conj_I]
    simp only [map_add, map_mul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      neg_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [← map_mul f Pᵀ Q, e, map_mul f Qᵀ P]
    abel
  have hdet := congrArg Matrix.det hg
  rw [det_mul, h0, mul_zero, ← RingHom.map_det] at hdet
  simpa using hdet.symm

/-- **Finitely many twists are singular.** -/
theorem finite_setOf_det_eq_zero (h : IsLagrangianPair P Q) :
    {N : ℤ | (P + N • Q).det = 0}.Finite := by
  set f : ℤ[X] := ((C : ℤ →+* ℤ[X]).mapMatrix P +
    (X : ℤ[X]) • (C : ℤ →+* ℤ[X]).mapMatrix Q).det
  have hev : ∀ {A : Type} [CommRing A] (x : A), Polynomial.eval₂ (Int.castRingHom A) x f =
      ((Int.castRingHom A).mapMatrix P + x • (Int.castRingHom A).mapMatrix Q).det := by
    intro A _ x
    rw [← coe_eval₂RingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, coe_eval₂RingHom, map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
  have hf : f ≠ 0 := fun hf => h.det_add_I_smul_ne_zero <| by rw [← hev, hf, eval₂_zero]
  refine (finite_setOfPred_isRoot hf).subset fun N hN => ?_
  have e := hev (A := ℤ) N
  rw [Int.castRingHom_int, RingHom.mapMatrix_id] at e
  exact e.trans hN

end IsLagrangianPair

end FloerTheory.GradingAgreement
