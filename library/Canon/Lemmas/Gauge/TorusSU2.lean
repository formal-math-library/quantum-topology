/-
Diagonal elements of `SU(2)` and the diagonal torus.
-/
import Canon.Lemmas.Gauge.Holonomy
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Diagonal elements of `SU(2)`

A diagonal element of `SU(2)` is `diag(a, b)` with `a b = 1`, and its inverse is `diag(b, a)`.
Conjugation by it fixes the diagonal matrices.

## Main definitions and results

* `Gauge.torusSU2`: the diagonal torus, `u ↦ diag(u, u⁻¹)` on the unit circle;
  `Gauge.coe_torusSU2_exp`: the element of angle `θ` is `diag(e^{iθ}, e^{-iθ})`.
* `Gauge.coe_inv_of_isDiag`: the inverse of `diag(a, b)` is `diag(b, a)`.
* `Gauge.conj_diagonal`: conjugation by a diagonal element fixes the diagonal matrices.
* `Gauge.isDiag_circle_torusSU2`: the flat `SU(2)`-connection on the circle with a holonomy in
  the diagonal torus around the circle has diagonal holonomies.
-/

namespace Gauge

/-- The matrix of an element of `SU(2)` times the matrix of its inverse is the identity. -/
theorem coe_mul_coe_inv (s : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (s : Matrix (Fin 2) (Fin 2) ℂ) * ((s⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  rfl

/-- The diagonal entries of a diagonal element of `SU(2)` have product `1`. -/
theorem diag_mul_diag_of_isDiag (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : (s : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) :
    (s : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (s : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  have hdet : (s : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.1 s.2).2
  rwa [Matrix.det_fin_two, hs (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at hdet

/-- A diagonal element of `SU(2)` is `diag(a, b)`, `a` and `b` its diagonal entries. -/
theorem coe_eq_diagonal_of_isDiag (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : (s : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) :
    (s : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal
      ![(s : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (s : Matrix (Fin 2) (Fin 2) ℂ) 1 1] := by
  conv_lhs => rw [← hs.diagonal_diag]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The inverse of the diagonal element `diag(a, b)` of `SU(2)` is `diag(b, a)`. -/
theorem coe_inv_of_isDiag (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : (s : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) :
    ((s⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal
      ![(s : Matrix (Fin 2) (Fin 2) ℂ) 1 1, (s : Matrix (Fin 2) (Fin 2) ℂ) 0 0] := by
  have h := diag_mul_diag_of_isDiag s hs
  have hl : Matrix.diagonal
      ![(s : Matrix (Fin 2) (Fin 2) ℂ) 1 1, (s : Matrix (Fin 2) (Fin 2) ℂ) 0 0] *
      (s : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    conv_lhs => rw [coe_eq_diagonal_of_isDiag s hs]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · simpa [mul_comm] using h
    · simpa using h
  calc ((s⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal
          ![(s : Matrix (Fin 2) (Fin 2) ℂ) 1 1, (s : Matrix (Fin 2) (Fin 2) ℂ) 0 0] *
          ((s : Matrix (Fin 2) (Fin 2) ℂ) *
            ((s⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
    _ = _ := by rw [coe_mul_coe_inv, Matrix.mul_one]

/-- The adjoint action of a diagonal element of `SU(2)` fixes the diagonal matrices, the Cartan
part. -/
theorem conj_diagonal (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : (s : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) (d : Fin 2 → ℂ) :
    (s : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal d *
        ((s⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal d := by
  have h := diag_mul_diag_of_isDiag s hs
  rw [coe_inv_of_isDiag s hs]
  conv_lhs => rw [coe_eq_diagonal_of_isDiag s hs]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.diagonal_apply_eq, Matrix.cons_val_one]
    linear_combination d 0 * h
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.diagonal_apply_eq]
    linear_combination d 1 * h

/-- The diagonal torus of `SU(2)`: the homomorphism from the unit circle that sends `u` to
`diag(u, u⁻¹)`. -/
noncomputable def torusSU2 : Circle →* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun u := ⟨Matrix.diagonal ![(u : ℂ), ((u⁻¹ : Circle) : ℂ)], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i
      · simp [← Circle.coe_inv_eq_conj]
      · simp [← Circle.coe_inv_eq_conj]
    · simp⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal ![((1 : Circle) : ℂ), (((1 : Circle)⁻¹ : Circle) : ℂ)] = 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  map_mul' u v := by
    apply Subtype.ext
    change Matrix.diagonal ![((u * v : Circle) : ℂ), (((u * v)⁻¹ : Circle) : ℂ)] =
      Matrix.diagonal ![(u : ℂ), ((u⁻¹ : Circle) : ℂ)] *
        Matrix.diagonal ![(v : ℂ), ((v⁻¹ : Circle) : ℂ)]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [mul_comm]

/-- The matrix of an element of the diagonal torus. -/
theorem coe_torusSU2 (u : Circle) :
    (torusSU2 u : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(u : ℂ), ((u⁻¹ : Circle) : ℂ)] :=
  rfl

/-- The elements of the diagonal torus are diagonal matrices. -/
theorem isDiag_torusSU2 (u : Circle) : (torusSU2 u : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
  rw [coe_torusSU2]
  exact Matrix.isDiag_diagonal _

/-- The element of the diagonal torus of angle `θ` is `diag(e^{iθ}, e^{-iθ})`. -/
theorem coe_torusSU2_exp (θ : ℝ) :
    (torusSU2 (Circle.exp θ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] := by
  rw [coe_torusSU2]
  congr 1
  funext i
  fin_cases i
  · simp [Circle.coe_exp]
  · simp [Circle.coe_exp, ← Circle.exp_neg]

/-- The flat `SU(2)`-connection on the unit circle whose holonomy around the circle is the
element `diag(u, u⁻¹)` of the diagonal torus: all its holonomies are diagonal matrices. -/
theorem isDiag_circle_torusSU2 (z u : Circle) (γ : FundamentalGroup Circle z) :
    (circleHolonomy z (torusSU2 u) γ : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
  rw [circleHolonomy_apply, ← map_zpow]
  exact isDiag_torusSU2 _

/-- The holonomy of the flat `SU(2)`-connection on the unit circle given by the element
`diag(u, u⁻¹)` of the diagonal torus, around the loop running once around the circle. -/
theorem coe_circle_torusSU2_holonomy_loop (a : ℝ) (u : Circle) :
    (circleHolonomy (Circle.exp a) (torusSU2 u) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (Circle.loop a 1))) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(u : ℂ), ((u⁻¹ : Circle) : ℂ)] := by
  rw [circleHolonomy_loop, zpow_one, coe_torusSU2]

end Gauge
