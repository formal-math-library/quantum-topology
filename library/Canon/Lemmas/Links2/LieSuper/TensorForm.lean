/-
The product of three symplectic forms of planes.
-/
import Canon.LieSuper.Classical

/-!
# The symplectic form on the tensor product of three planes

The tensor product of three planes carries the product of their symplectic forms, a skew-symmetric
form. A matrix of trace zero acts on each of the planes by an infinitesimal isometry, and the
`sl(2)`-valued pairing of two tensors is dual to this action for the trace form.

## Main definitions

* `Published2.LieSuper.tensorForm T U`: the form on two tensors.
-/

namespace Published2.LieSuper

open LieSuperalgebraB Matrix

variable {K : Type*} [Field K]

/-- The product of the symplectic forms of three planes, on two tensors. -/
def tensorForm (T U : Tensor₃ K) : K :=
  ∑ i, ∑ i', symplecticTwo K i i' * contractFirst T U i i'

theorem tensorForm_add_left (T T' U : Tensor₃ K) :
    tensorForm (T + T') U = tensorForm T U + tensorForm T' U := by
  simp only [tensorForm, contractFirst, of_apply, Pi.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem tensorForm_sub_left (T T' U : Tensor₃ K) :
    tensorForm (T - T') U = tensorForm T U - tensorForm T' U := by
  rw [eq_sub_iff_add_eq, ← tensorForm_add_left, sub_add_cancel]

theorem tensorForm_add_right (T U U' : Tensor₃ K) :
    tensorForm T (U + U') = tensorForm T U + tensorForm T U' := by
  simp only [tensorForm, contractFirst, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem tensorForm_sub_right (T U U' : Tensor₃ K) :
    tensorForm T (U - U') = tensorForm T U - tensorForm T U' := by
  rw [eq_sub_iff_add_eq, ← tensorForm_add_right, sub_add_cancel]

/-- The form is skew-symmetric, as the product of three skew-symmetric forms. -/
theorem tensorForm_swap (T U : Tensor₃ K) : tensorForm U T = -tensorForm T U := by
  simp [tensorForm, contractFirst, symplecticTwo, Fin.sum_univ_two]
  ring

theorem tensorForm_swapLeft (T U : Tensor₃ K) :
    tensorForm (swapLeft T) U = tensorForm T (swapLeft U) := by
  simp [tensorForm, contractFirst, swapLeft, symplecticTwo, Fin.sum_univ_two]
  ring

theorem tensorForm_swapOuter (T U : Tensor₃ K) :
    tensorForm (swapOuter T) U = tensorForm T (swapOuter U) := by
  simp [tensorForm, contractFirst, swapOuter, symplecticTwo, Fin.sum_univ_two]
  ring

/-- The `sl(2)`-valued pairing is dual to the action on the first index. -/
theorem trace_pairFirst {A : Matrix (Fin 2) (Fin 2) K} (hA : Matrix.trace A = 0) (T U : Tensor₃ K) :
    Matrix.trace (pairFirst T U * A) = 2 * tensorForm T (actFirst A U) := by
  rw [trace_fin_two] at hA
  simp [tensorForm, pairFirst, contractFirst, actFirst, symplecticTwo, Fin.sum_univ_two,
    trace_fin_two, Matrix.mul_apply, eq_neg_of_add_eq_zero_right hA]
  ring

/-- A matrix of trace zero acts by an infinitesimal isometry. -/
theorem tensorForm_actFirst {A : Matrix (Fin 2) (Fin 2) K} (hA : Matrix.trace A = 0)
    (T U : Tensor₃ K) : tensorForm (actFirst A T) U = -tensorForm T (actFirst A U) := by
  rw [trace_fin_two] at hA
  simp [tensorForm, contractFirst, actFirst, symplecticTwo, Fin.sum_univ_two,
    eq_neg_of_add_eq_zero_right hA]
  ring

/-- The form is non-degenerate. -/
theorem eq_zero_of_tensorForm {T : Tensor₃ K} (h : ∀ U, tensorForm T U = 0) : T = 0 := by
  funext i j k
  have h1 := h fun i' j' k' => if i' = i ∨ j' = j ∨ k' = k then 0 else 1
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simpa [tensorForm, contractFirst, symplecticTwo, Fin.sum_univ_two] using h1

/-- The trace form of the matrices of trace zero is invariant. -/
theorem trace_commutator_mul (A B C : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace ((A * B - B * A) * C) = Matrix.trace (A * (B * C - C * B)) := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (B * A) C,
    trace_mul_comm A (C * B), mul_assoc]

/-- The trace form is non-degenerate on the matrices of trace zero. -/
theorem eq_zero_of_trace_mul (h2 : (2 : K) ≠ 0) {A : Matrix (Fin 2) (Fin 2) K}
    (hA : Matrix.trace A = 0) (h : ∀ B, Matrix.trace B = 0 → Matrix.trace (A * B) = 0) : A = 0 := by
  have h00 := h !![1, 0; 0, -1] (by simp [trace_fin_two])
  have h01 := h !![0, 0; 1, 0] (by simp [trace_fin_two])
  have h10 := h !![0, 1; 0, 0] (by simp [trace_fin_two])
  rw [trace_fin_two] at hA
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add, mul_neg] at h00 h01 h10
  have h3 : A 0 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : 2 * A 0 0 = 0)).resolve_left h2
    linear_combination h00 + hA
  ext i j
  fin_cases i <;> fin_cases j
  · exact h3
  · exact h01
  · exact h10
  · simpa [h3] using hA

end Published2.LieSuper
