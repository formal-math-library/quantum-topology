import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Identity
import Mathlib.Analysis.Matrix.Order

/-!
# Fields of type `(1, 0)` with closed dual form

The metric with the Levi form of a function as its matrix turns a field of type `(1, 0)` into a form
of type `(0, 1)`. If the form is closed, then the derivative of type `(0, 1)` of the field is a
symmetric map, and its square has nonnegative trace.

## Main definitions

* `FurtherTheory.Faithful.dualForm`: the form.

## Main results

* `FurtherTheory.Faithful.isSymm_levi_mul_dBar`: the derivative is symmetric for closed forms.
* `FurtherTheory.Faithful.re_sum_mul_conj_nonneg`: the trace.
-/

open Matrix
open scoped ContDiff ComplexConjugate Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ} {φ : (Fin m → ℂ) → ℝ} {W : (Fin m → ℂ) → Fin m → ℂ} {z : Fin m → ℂ}

/-- The trace of the square of a conjugate linear map with matrix `B` that is symmetric for the
scalar product with matrix `H` is not negative. -/
theorem re_sum_mul_conj_nonneg {H B : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    (hB : (Hᵀ * B).IsSymm) : 0 ≤ (∑ a, ∑ c, B a c * conj (B c a)).re := by
  have hK : (Hᵀ)⁻¹.PosDef := hH.transpose.inv
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.posSemidef.nonneg
  have hB1 : B = (Hᵀ)⁻¹ * (Hᵀ * B) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 hH.transpose.isUnit), Matrix.one_mul]
  have hS : (Hᵀ * B)ᴴᵀ = (Hᵀ * B)ᴴ := by
    ext a c
    exact congrArg star (congrFun₂ hB.eq c a)
  have h1 : Bᴴᵀ = (Hᵀ)⁻¹ᵀ * (Hᵀ * B)ᴴ := by
    conv_lhs => rw [hB1]
    rw [conjTranspose_mul, transpose_mul, hK.1.eq, hS]
  have h2 : ∀ K S : Matrix (Fin m) (Fin m) ℂ,
      (Rᴴ * R * S * (K * Sᴴ)).trace = (R * S * K * (R * S)ᴴ).trace := fun K S => by
    rw [conjTranspose_mul, ← Matrix.mul_assoc (R * S * K), Matrix.trace_mul_comm (R * S * K * Sᴴ)]
    simp only [Matrix.mul_assoc]
  have h3 : (∑ a, ∑ c, B a c * conj (B c a)) =
      (R * (Hᵀ * B) * (Hᵀ)⁻¹ᵀ * (R * (Hᵀ * B))ᴴ).trace := by
    rw [← h2, ← h1, ← star_eq_conjTranspose, ← hR, ← hB1]
    rfl
  rw [h3]
  exact (Complex.le_def.1
    (hK.transpose.posSemidef.mul_mul_conjTranspose_same (R * (Hᵀ * B))).trace_nonneg).1

/-- The form of type `(0, 1)` that is dual to a field of type `(1, 0)` for the metric with potential
`φ`. -/
def dualForm (φ : (Fin m → ℂ) → ℝ) (W : (Fin m → ℂ) → Fin m → ℂ) (z : Fin m → ℂ) : Fin m → ℂ :=
  (levi φ z)ᵀ.mulVec (W z)

/-- The dual form of a smooth field is smooth. -/
theorem contDiffAt_dualForm (hφ : ContDiffAt ℝ ∞ φ z) (hW : ContDiffAt ℝ ∞ W z) :
    ContDiffAt ℝ ∞ (dualForm φ W) z := by
  refine contDiffAt_pi.2 fun a => ?_
  have h : (fun y => dualForm φ W y a) = fun y => ∑ b, levi φ y b a * W y b := rfl
  rw [h]
  exact ContDiffAt.sum fun b _ => (contDiffAt_wirtinger (contDiffAt_wirtinger
    (contDiffAt_ofReal_comp hφ) _ _) _ _).mul (contDiffAt_pi.1 hW b)

/-- The pairing of a field with its dual form is the Levi form. -/
theorem dotProduct_star_dualForm (hφ : (levi φ z).IsHermitian) : W z ⬝ᵥ star (dualForm φ W z) =
    ∑ a, ∑ b, levi φ z a b * (W z a * conj (W z b)) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : dualForm φ W z a = ∑ b, levi φ z b a * W z b := rfl
  rw [Pi.star_apply, h1, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_mul', hφ.apply a b, Complex.star_def]
  ring

/-- The form dual to the gradient of `v` is `∂̄v`. -/
theorem dualForm_dbarGrad (h : (levi φ z).PosDef) (v : (Fin m → ℂ) → ℂ) (a : Fin m) :
    dualForm φ (dbarGrad φ v) z a = dBar (Pi.single a 1) v z := by
  rw [dualForm, dbarGrad, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 h.transpose.isUnit), Matrix.one_mulVec]

/-- The derivative of a field with closed dual form is symmetric for the Levi form. -/
theorem isSymm_levi_mul_dBar (hφ : ContDiffAt ℝ ∞ φ z) (hW : DifferentiableAt ℝ W z)
    (hclosed : ∀ a c, dBar (Pi.single c 1) (fun y => dualForm φ W y a) z =
      dBar (Pi.single a 1) (fun y => dualForm φ W y c) z) :
    ((levi φ z)ᵀ * Matrix.of fun a c => dBar (Pi.single c 1) (fun y => W y a) z).IsSymm := by
  have hφ' : ∀ a, ContDiffAt ℝ ∞ (dHol (Pi.single a 1) fun y => (φ y : ℂ)) z := fun a =>
    contDiffAt_wirtinger (contDiffAt_ofReal_comp hφ) _ _
  have hd : ∀ a c, DifferentiableAt ℝ (fun y => levi φ y a c) z := fun a c =>
    (contDiffAt_wirtinger (hφ' a) _ _).differentiableAt (by simp)
  have hWd := differentiableAt_pi.1 hW
  have h1 : ∀ b c, ∑ a, levi φ z a b * dBar (Pi.single c 1) (fun y => W y a) z =
      dBar (Pi.single c 1) (fun y => dualForm φ W y b) z -
        ∑ a, dBar (Pi.single c 1) (fun y => levi φ y a b) z * W z a := fun b c => by
    have h2 : (fun y => dualForm φ W y b) = fun y => ∑ a, levi φ y a b * W y a := rfl
    rw [h2, dBar, wirtinger_sum fun a _ => (hd a b).fun_mul (hWd a), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [wirtinger_mul (hd a b) (hWd a)]
    ring
  have h3 : ∀ a b c, dBar (Pi.single c 1) (fun y => levi φ y a b) z =
      dBar (Pi.single b 1) (fun y => levi φ y a c) z := fun a b c => wirtinger_comm (hφ' a) _ _ _ _
  ext b c
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [h1, h1, hclosed]
  simp only [h3 _ b c]

end FurtherTheory.Faithful
