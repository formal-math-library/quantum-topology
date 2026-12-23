/-
Simple two-forms on four-dimensional spaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FieldForm

/-!
# Simple two-forms

Two vectors of a four-dimensional Euclidean space with an orientation give a two-form, the volume of
the parallelepipeds with these two edges.  Its kernel is spanned by the two vectors.

## Main definition

* `FurtherProofs.Orbifold.planeForm v w`: the two-form.
-/

open scoped Matrix Quaternion
open FurtherProofs.InstantonKnot (fieldForm productMatrix)
open FurtherProofs.Orbifold.Official (productMatrix_fieldForm)
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The two-form of the volumes of the parallelepipeds with the edges `v` and `w`. -/
def planeForm (v w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p (i j : Fin 4) : ℝ := v i * w j - v j * w i
  !![0, p 2 3, p 3 1, p 1 2; p 3 2, 0, p 0 3, p 2 0; p 1 3, p 3 0, 0, p 0 1; p 2 1, p 0 2, p 1 0, 0]

variable {v w : Fin 4 → ℝ}

theorem transpose_planeForm : (planeForm v w)ᵀ = -planeForm v w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeForm]

theorem continuous_planeForm :
    Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => planeForm p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [planeForm] <;> fun_prop

/-- The square is zero. -/
theorem pfaffian_planeForm : planeForm v w 0 1 * planeForm v w 2 3 -
    planeForm v w 0 2 * planeForm v w 1 3 + planeForm v w 0 3 * planeForm v w 1 2 = 0 := by
  simp [planeForm]
  ring

/-- The two-form on two vectors is a determinant. -/
private theorem dotProduct_planeForm (x y : Fin 4 → ℝ) :
    x ⬝ᵥ planeForm v w *ᵥ y = (Matrix.of ![v, w, x, y]).det := by
  simp [planeForm, Matrix.mulVec, dotProduct, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.succAbove]
  ring

/-- The two-form in another frame. -/
theorem mul_planeForm_mul (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B * planeForm (v ᵥ* B) (w ᵥ* B) * Bᵀ = B.det • planeForm v w := by
  ext i j
  have h1 (A C : Matrix (Fin 4) (Fin 4) ℝ) : (A * C * Aᵀ) i j = A i ⬝ᵥ C *ᵥ A j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply']
    rfl
  have h2 : (Matrix.of ![v, w, Pi.single i 1, Pi.single j 1]) * B =
      Matrix.of ![v ᵥ* B, w ᵥ* B, B i, B j] := by
    ext k l
    fin_cases k <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [h1, dotProduct_planeForm, ← h2, Matrix.det_mul, ← dotProduct_planeForm, mul_comm]
  simp

/-- The two-form is zero only for dependent vectors. -/
theorem planeForm_ne_zero (h : LinearIndependent ℝ ![v, w]) : planeForm v w ≠ 0 := by
  intro h0
  have h1 (i j) : v i * w j = v j * w i := by
    have h2 (i j) := congrFun (congrFun h0 i) j
    have h3 := h2 0 1
    have h4 := h2 0 2
    have h5 := h2 0 3
    have h6 := h2 1 2
    have h7 := h2 1 3
    have h8 := h2 2 3
    simp [planeForm] at h3 h4 h5 h6 h7 h8
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [LinearIndependent.pair_iff] at h
  have hv : v ≠ 0 := fun hv => one_ne_zero (h 1 0 (by simp [hv])).1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine hi (h (-w i) (v i) (funext fun j => ?_)).2
  simp [h1 i j, mul_comm]

/-- Two-forms without time components are of this kind. -/
theorem eq_planeForm {a : Matrix (Fin 4) (Fin 4) ℝ} (h : aᵀ = -a) (h0 : ∀ i, a 0 i = 0) :
    a = planeForm (Pi.single 0 1) ![0, a 2 3, a 3 1, a 1 2] := by
  have h1 (i j) : a j i = -a i j := congrFun (congrFun h i) j
  have h2 (i) : a i i = 0 := by linarith [h1 i i]
  have h3 (i) : a i 0 = 0 := by rw [h1, h0, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeForm, h0, h2, h3, h1 1 2, h1 2 3, h1 1 3]

/-- **The self-dual part** for the image under an almost complex structure. -/
theorem selfDual_planeForm (u : PiLp 2 fun _ : Fin 3 => ℝ) (i : Fin 3) :
    selfDual (planeForm v (productMatrix (fieldForm u) *ᵥ v)) i = (v ⬝ᵥ v) * u i := by
  rw [productMatrix_fieldForm]
  fin_cases i <;>
    simp [selfDual, planeForm, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

end FurtherProofs.Orbifold
