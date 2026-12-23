/-
Matrices which turn a plane around a line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrices which turn a plane around a line

The matrices `turnRows x y k a b c` depend smoothly on their entries, and they are invertible if
`x ^ 2 + y ^ 2 = 1`, `k` is not zero and the axis `(a, b, c)` is not zero.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rows of a linear map which fixes the vector `(a, b, c)` up to a factor and turns the plane
across it, `k` times longer in the first direction. -/
def turnRows (x y k a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let n := a ^ 2 + b ^ 2 + c ^ 2
  !![n * y + (1 - y) * a ^ 2, (n * x * c + (1 - y) * (a * b)) / k,
      (-(n * x * b) + (1 - y) * (a * c)) / k;
    (-(n * x * c) + (1 - y) * (a * b)) * k, n * y + (1 - y) * b ^ 2,
      n * x * a + (1 - y) * (b * c);
    (n * x * b + (1 - y) * (a * c)) * k, -(n * x * a) + (1 - y) * (b * c),
      n * y + (1 - y) * c ^ 2]

theorem det_turnRows {x y k a b c : ℝ} (hk : k ≠ 0) :
    (turnRows x y k a b c).det =
      (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 * (y ^ 2 + x ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
  rw [turnRows, Matrix.det_fin_three]
  simp
  field_simp
  ring

/-- Around the third axis the plane of the first two is turned back. -/
theorem turnRows_mul {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    turnRows x y 1 0 0 1 * !![y, -x, 0; x, y, 0; 0, 0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnRows, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

/-- The rows for an axis in the plane of the second and the third coordinate. -/
theorem turnRows_eq {x y k α β : ℝ} (hk : 0 < k) (h : k ^ 2 = α ^ 2 + β ^ 2) :
    turnRows x y k 0 (-(β / k)) (α / k) =
      !![y, x * ((α ^ 2 + β ^ 2)⁻¹ * α), x * ((α ^ 2 + β ^ 2)⁻¹ * β);
        -(x * α), 1 + (y - 1) * α * ((α ^ 2 + β ^ 2)⁻¹ * α),
          (y - 1) * α * ((α ^ 2 + β ^ 2)⁻¹ * β);
        -(x * β), (y - 1) * β * ((α ^ 2 + β ^ 2)⁻¹ * α),
          1 + (y - 1) * β * ((α ^ 2 + β ^ 2)⁻¹ * β)] := by
  have h1 : (β / k) ^ 2 + (α / k) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, add_comm, ← h, div_self (by positivity)]
  rw [← h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnRows, h1] <;> field_simp <;>
    first | ring1 | linear_combination (y - 1) * h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

theorem contDiffOn_rows_mul {P Q : E → Matrix (Fin 3) (Fin 3) ℝ}
    (hP : ∀ i j, ContDiffOn ℝ ∞ (fun p => P p i j) S)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (fun p => Q p i j) S) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => (P p * Q p) i j) S := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun l _ => (hP i l).mul (hQ l j)

theorem contDiffOn_turnRows {x y k a b c : E → ℝ} (hx : ContDiffOn ℝ ∞ x S)
    (hy : ContDiffOn ℝ ∞ y S) (hk : ContDiffOn ℝ ∞ k S) (ha : ContDiffOn ℝ ∞ a S)
    (hb : ContDiffOn ℝ ∞ b S) (hc : ContDiffOn ℝ ∞ c S) (hk0 : ∀ p ∈ S, k p ≠ 0) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => turnRows (x p) (y p) (k p) (a p) (b p) (c p) i j) S := by
  fin_cases i <;> fin_cases j <;> simp [turnRows] <;> fun_prop (disch := assumption)

end FurtherProofs.PropertyP
