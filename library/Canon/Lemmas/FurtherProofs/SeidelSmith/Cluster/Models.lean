import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularValues
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Polynomials of matrices near a double root

Let `Q` be a polynomial of `2 × 2` matrices and `d` a simple root of its determinant.  Near
`(x - e) Q` there are two families of polynomials with the same roots as `Q`, but for two or three
roots near `e`.  Both depend on one more matrix and agree where both are defined.

## Main definitions

* `FurtherProofs.SeidelSmith.kernelProjection`: the projection to the kernel of `Q(d)`.
* `FurtherProofs.SeidelSmith.linearModel`: two roots of the determinant move.
* `FurtherProofs.SeidelSmith.cubicModel`: the root `d` moves as well.

## Main results

* `FurtherProofs.SeidelSmith.det_linearModel`
* `FurtherProofs.SeidelSmith.det_cubicModel`
* `FurtherProofs.SeidelSmith.linearModel_eq_cubicModel`
-/

open Matrix Polynomial

noncomputable section

namespace FurtherProofs.SeidelSmith

section RankOne

variable {A : Type*} [CommRing A] {P : Matrix (Fin 2) (Fin 2) A}

/-- A `2 × 2` matrix of trace one and determinant zero is a projection. -/
theorem mul_self_of_trace_eq_one (h : P.trace = 1) (h' : P.det = 0) : P * P = P := by
  rw [Matrix.trace_fin_two] at h
  rw [Matrix.det_fin_two] at h'
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  match i, j with
  | 0, 0 => linear_combination P 0 0 * h - h'
  | 0, 1 => linear_combination P 0 1 * h
  | 1, 0 => linear_combination P 1 0 * h
  | 1, 1 => linear_combination P 1 1 * h - h'

/-- A matrix between two projections to a line. -/
theorem mul_mul_of_det_eq_zero (h' : P.det = 0) (N : Matrix (Fin 2) (Fin 2) A) :
    P * N * P = (P * N).trace • P := by
  rw [Matrix.det_fin_two] at h'
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.smul_apply,
    smul_eq_mul]
  match i, j with
  | 0, 0 => linear_combination -N 1 1 * h'
  | 0, 1 => linear_combination N 0 1 * h'
  | 1, 0 => linear_combination N 1 0 * h'
  | 1, 1 => linear_combination -N 0 0 * h'

/-- The determinant of a sum with multiples of two complementary projections. -/
theorem det_smul_add_smul_add (h : P.trace = 1) (h' : P.det = 0) (a b : A)
    (m : Matrix (Fin 2) (Fin 2) A) : (a • (1 - P) + b • P + m).det =
      a * b + a * (P * m).trace + b * ((1 - P) * m).trace + m.det := by
  rw [Matrix.trace_fin_two] at h
  rw [Matrix.det_fin_two] at h'
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero]
  linear_combination (a * (b - a) + (b - a) * (m 0 0 + m 1 1)) * h + (b - a) ^ 2 * h'

/-- The determinant of a sum with a scalar matrix. -/
theorem det_smul_one_add (a : A) (m : Matrix (Fin 2) (Fin 2) A) :
    (a • 1 + m).det = a ^ 2 + a * m.trace + m.det := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero]
  ring

end RankOne

/-- The value of a polynomial of matrices. -/
def value (d : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ :=
  (evalRingHom d).mapMatrix Q

/-- The projection to the kernel of `Q(d)` for a simple root `d` of the determinant of `Q`, when `κ`
is the inverse of the derivative of the determinant. -/
def kernelProjection (κ d : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ :=
  κ • ((value d Q).adjugate * value d (Q.map derivative))

/-- The product of `Q` with the projection to the kernel of `Q(d)`, divided by `x - d`. -/
def reduced (κ d : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Q.map (· /ₘ (X - C d)) * C.mapMatrix (kernelProjection κ d Q)

/-- The product of `Q` with `x - e - N`, changed by `t` times a unipotent factor. -/
def linearModel (e d κ t : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ[X] :=
  (Q + reduced κ d Q * C.mapMatrix (t • (N * (1 - kernelProjection κ d Q)))) *
    ((X - C e) • 1 - C.mapMatrix N)

/-- The polynomial `(x - e) Q` deformed by the matrix `m` so that the root `d` moves as well. -/
def cubicModel (e d κ : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ[X] :=
  (X - C e) • Q + (Q * C.mapMatrix (1 - kernelProjection κ d Q) + reduced κ d Q) * C.mapMatrix m -
    ((X - C d) * C ((1 - kernelProjection κ d Q) * m).trace) • reduced κ d Q

variable {e d κ t : ℂ} {Q : Matrix (Fin 2) (Fin 2) ℂ[X]} {R : ℂ[X]}
  {N m : Matrix (Fin 2) (Fin 2) ℂ}

/-- The determinant of a value. -/
theorem det_value : (value d Q).det = Q.det.eval d :=
  ((evalRingHom d).map_det Q).symm

/-- The values of a product. -/
theorem value_mul (P Q : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    value d (P * Q) = value d P * value d Q :=
  map_mul _ _ _

/-- The values of a constant polynomial. -/
theorem value_mapMatrix_C (N : Matrix (Fin 2) (Fin 2) ℂ) : value d (C.mapMatrix N) = N := by
  ext i j
  simp [value]

/-- The trace of a constant polynomial. -/
theorem trace_mapMatrix_C (N : Matrix (Fin 2) (Fin 2) ℂ) :
    (C.mapMatrix N : Matrix (Fin 2) (Fin 2) ℂ[X]).trace = C N.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, C_add]
  rfl

section Projection

variable (hQ : Q.det = (X - C d) * R)
include hQ

theorem value_mul_kernelProjection : value d Q * kernelProjection κ d Q = 0 := by
  rw [kernelProjection, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, det_value, hQ]
  simp

theorem det_kernelProjection : (kernelProjection κ d Q).det = 0 := by
  rw [kernelProjection, Matrix.det_smul, Matrix.det_mul, Matrix.det_adjugate, det_value, hQ]
  simp

/-- The quotient by `x - d`. -/
theorem smul_reduced :
    (X - C d) • reduced κ d Q = Q * C.mapMatrix (kernelProjection κ d Q) := by
  have h : (X - C d) • Q.map (· /ₘ (X - C d)) = Q - C.mapMatrix (value d Q) := by
    ext1 a b
    have h := modByMonic_add_div (Q a b) (X - C d)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    exact eq_sub_of_add_eq' h
  rw [reduced, ← Matrix.smul_mul, h, sub_mul, ← map_mul, value_mul_kernelProjection hQ, map_zero,
    sub_zero]

variable (hκ : κ * R.eval d = 1)
include hκ

theorem trace_kernelProjection : (kernelProjection κ d Q).trace = 1 := by
  have h := congrArg (fun p => (derivative p).eval d) hQ
  simp only [Matrix.det_fin_two, derivative_sub, derivative_mul, eval_add, eval_sub, eval_mul,
    derivative_X, derivative_C, eval_X, eval_C, sub_self, sub_zero, zero_mul, add_zero,
    one_mul] at h
  rw [← hκ, ← h, kernelProjection, Matrix.trace_smul, Matrix.trace_fin_two, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  simp only [value, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, coe_evalRingHom]
  ring

theorem kernelProjection_mul_self :
    kernelProjection κ d Q * kernelProjection κ d Q = kernelProjection κ d Q :=
  mul_self_of_trace_eq_one (trace_kernelProjection hQ hκ) (det_kernelProjection hQ)

/-- **The determinant of the linear model.** -/
theorem det_linearModel (hN : N.trace = 0) :
    (linearModel e d κ t Q N).det = Q.det * ((X - C e) ^ 2 + C N.det) := by
  have h3 : (Q + reduced κ d Q * C.mapMatrix (t • (N * (1 - kernelProjection κ d Q)))).det =
      Q.det := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero d)) ?_
    have h4 : (X - C d) • (Q + reduced κ d Q *
        C.mapMatrix (t • (N * (1 - kernelProjection κ d Q)))) =
        Q * ((X - C d) • 1 + C.mapMatrix (kernelProjection κ d Q *
          (t • (N * (1 - kernelProjection κ d Q))))) := by
      rw [smul_add, ← Matrix.smul_mul, smul_reduced hQ, mul_add, map_mul, Matrix.mul_smul, mul_one,
        Matrix.mul_assoc]
    have h5 := congrArg Matrix.det h4
    have h6 : (kernelProjection κ d Q * (t • (N * (1 - kernelProjection κ d Q)))).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, sub_mul, one_mul, kernelProjection_mul_self hQ hκ, sub_self,
        Matrix.zero_mul, Matrix.trace_zero, smul_zero]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, det_smul_one_add, trace_mapMatrix_C, h6,
      ← RingHom.map_det, Matrix.det_mul, det_kernelProjection hQ, zero_mul, C_0, mul_zero, add_zero,
      add_zero] at h5
    rw [h5, mul_comm]
  rw [linearModel, Matrix.det_mul, h3, sub_eq_add_neg, ← map_neg, det_smul_one_add,
    trace_mapMatrix_C, ← RingHom.map_det, Matrix.trace_neg, hN, Matrix.det_neg]
  simp

/-- The products of the first factor of the cubic model with the two projections. -/
theorem factor_mul : (Q * C.mapMatrix (1 - kernelProjection κ d Q) + reduced κ d Q) *
      C.mapMatrix (kernelProjection κ d Q) = reduced κ d Q ∧
    (Q * C.mapMatrix (1 - kernelProjection κ d Q) + reduced κ d Q) *
      C.mapMatrix (1 - kernelProjection κ d Q) = Q * C.mapMatrix (1 - kernelProjection κ d Q) := by
  have h := kernelProjection_mul_self hQ hκ
  have h1 : (1 - kernelProjection κ d Q) * kernelProjection κ d Q = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  have h2 : kernelProjection κ d Q * (1 - kernelProjection κ d Q) = 0 := by
    rw [mul_sub, mul_one, h, sub_self]
  have h3 : (1 - kernelProjection κ d Q) * (1 - kernelProjection κ d Q) =
      1 - kernelProjection κ d Q := by
    rw [mul_sub, mul_one, h1, sub_zero]
  rw [add_mul, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul, reduced,
    Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul, h, h1, h2, h3, map_zero,
    Matrix.mul_zero, Matrix.mul_zero, zero_add, add_zero]
  exact ⟨rfl, rfl⟩

/-- The cubic model as a product. -/
theorem cubicModel_eq_mul : cubicModel e d κ Q m =
    (Q * C.mapMatrix (1 - kernelProjection κ d Q) + reduced κ d Q) *
      ((X - C e) • (1 - C.mapMatrix (kernelProjection κ d Q)) +
        ((X - C d) * (X - C e - C ((1 - kernelProjection κ d Q) * m).trace)) •
          C.mapMatrix (kernelProjection κ d Q) + C.mapMatrix m) := by
  obtain ⟨h1, h2⟩ := factor_mul hQ hκ
  have h3 : (X - C d) • reduced κ d Q + Q * C.mapMatrix (1 - kernelProjection κ d Q) = Q := by
    rw [smul_reduced hQ, ← mul_add, ← map_add, add_sub_cancel, map_one, mul_one]
  have h4 : (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) - C.mapMatrix (kernelProjection κ d Q) =
      C.mapMatrix (1 - kernelProjection κ d Q) := by
    rw [map_sub, map_one]
  rw [h4, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, h1, h2, cubicModel]
  nth_rewrite 1 [← h3]
  module

/-- The determinant of the first factor of the cubic model. -/
theorem det_factor :
    (Q * C.mapMatrix (1 - kernelProjection κ d Q) + reduced κ d Q).det = R := by
  have h1 : (C.mapMatrix (kernelProjection κ d Q)).trace = 1 := by
    rw [trace_mapMatrix_C, trace_kernelProjection hQ hκ, C_1]
  have h2 : (C.mapMatrix (kernelProjection κ d Q)).det = 0 := by
    rw [← RingHom.map_det, det_kernelProjection hQ, C_0]
  refine mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero d)) ?_
  have h4 : (X - C d) • (Q * C.mapMatrix (1 - kernelProjection κ d Q) + reduced κ d Q) =
      Q * ((X - C d) • (1 - C.mapMatrix (kernelProjection κ d Q)) +
        (1 : ℂ[X]) • C.mapMatrix (kernelProjection κ d Q) + 0) := by
    rw [smul_add, smul_reduced hQ, map_sub, map_one, one_smul, add_zero, mul_add, Matrix.mul_smul]
  have h5 := congrArg Matrix.det h4
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, det_smul_add_smul_add h1 h2, hQ] at h5
  rw [h5]
  simp
  ring

/-- **The determinant of the cubic model.** -/
theorem det_cubicModel : (cubicModel e d κ Q m).det =
    R * ((X - C d) * ((X - C e) ^ 2 - C ((1 - kernelProjection κ d Q) * m).trace ^ 2) +
      C (kernelProjection κ d Q * m).trace * (X - C e) + C m.det) := by
  have h1 : (C.mapMatrix (kernelProjection κ d Q)).trace = 1 := by
    rw [trace_mapMatrix_C, trace_kernelProjection hQ hκ, C_1]
  have h2 : (C.mapMatrix (kernelProjection κ d Q)).det = 0 := by
    rw [← RingHom.map_det, det_kernelProjection hQ, C_0]
  have h3 : ((1 - C.mapMatrix (kernelProjection κ d Q)) * C.mapMatrix m).trace =
      C ((1 - kernelProjection κ d Q) * m).trace := by
    rw [← trace_mapMatrix_C, map_mul, map_sub, map_one]
  rw [cubicModel_eq_mul hQ hκ, Matrix.det_mul, det_factor hQ hκ, det_smul_add_smul_add h1 h2,
    ← map_mul, trace_mapMatrix_C, ← RingHom.map_det, h3]
  ring

/-- **The two models agree.** -/
theorem linearModel_eq_cubicModel (hN : N.trace = 0) :
    linearModel e d κ 1 Q N = cubicModel e d κ Q
      ((1 - kernelProjection κ d Q + kernelProjection κ d Q * N * (1 - kernelProjection κ d Q)) *
        ((d - e) • 1 - N) - (d - e) • (1 - kernelProjection κ d Q)) := by
  obtain ⟨h1, h2⟩ := factor_mul hQ hκ
  have hP := kernelProjection_mul_self hQ hκ
  have h3 : (X - C d) • reduced κ d Q + Q * C.mapMatrix (1 - kernelProjection κ d Q) = Q := by
    rw [smul_reduced hQ, ← mul_add, ← map_add, add_sub_cancel, map_one, mul_one]
  have h4 := mul_mul_of_det_eq_zero (det_kernelProjection (κ := κ) hQ) N
  have h6 : Q + reduced κ d Q * C.mapMatrix ((1 : ℂ) • (N * (1 - kernelProjection κ d Q))) =
      (Q * C.mapMatrix (1 - kernelProjection κ d Q) + reduced κ d Q) *
        ((X - C d) • C.mapMatrix (kernelProjection κ d Q) +
          C.mapMatrix (1 - kernelProjection κ d Q + kernelProjection κ d Q * N *
            (1 - kernelProjection κ d Q))) := by
    rw [map_add, mul_add, mul_add, Matrix.mul_smul, h1, h2,
      Matrix.mul_assoc (kernelProjection κ d Q), map_mul C.mapMatrix (kernelProjection κ d Q),
      ← Matrix.mul_assoc, h1, one_smul, ← add_assoc, h3]
  rw [cubicModel_eq_mul hQ hκ, linearModel, h6, Matrix.mul_assoc]
  generalize kernelProjection κ d Q = P at hP h4 ⊢
  generalize Q * C.mapMatrix (1 - P) + reduced κ d Q = F
  refine congrArg (F * ·) ?_
  -- the coefficient of the projection
  have h5 : ((1 - P) * ((1 - P + P * N * (1 - P)) * ((d - e) • 1 - N) - (d - e) • (1 - P))).trace =
      (P * N).trace := by
    have h7 : (1 - P) * (1 - P + P * N * (1 - P)) = 1 - P := by
      have h8 : (1 - P) * (P * N * (1 - P)) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc, sub_mul, one_mul, hP, sub_self, Matrix.zero_mul]
      rw [mul_add, h8, add_zero, mul_sub, mul_one, sub_mul, one_mul, hP, sub_self, sub_zero]
    have h9 : (1 - P) * (1 - P) = 1 - P := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hP, sub_self, sub_zero]
    rw [mul_sub, ← Matrix.mul_assoc, h7, Matrix.mul_smul, h9, mul_sub, Matrix.mul_smul, mul_one,
      sub_sub_cancel_left, Matrix.trace_neg, sub_mul, one_mul, Matrix.trace_sub, hN, zero_sub,
      neg_neg]
  rw [h5]
  have hs : ∀ (a : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ), C.mapMatrix (a • A) = C a • C.mapMatrix A :=
    fun a A => by
      ext1 i j
      exact C_mul
  have h4' := congrArg (C.mapMatrix : Matrix (Fin 2) (Fin 2) ℂ →+* _) h4
  rw [hs, map_mul, map_mul] at h4'
  simp only [map_sub, map_add, map_mul, map_one, hs, mul_sub, sub_mul, add_mul, mul_one, one_mul,
    Matrix.smul_mul, Matrix.mul_smul, h4']
  module

end Projection

end FurtherProofs.SeidelSmith
