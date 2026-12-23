/-
Traceless two by two matrices as a complex quadratic space.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

/-!
# Pairs and triples of traceless two by two matrices

The traceless matrices of size two form a complex quadratic space for the form
`⟨X, Y⟩ = -tr (XY) / 2`.  A pair whose Gram determinant is not zero is determined up to conjugacy
by its Gram matrix, and a basis by its Gram matrix and the trace of the product.

## Main results

* `Hyperbolic.Turnover.exists_conj_pair`: pairs with equal Gram matrices are conjugate.
* `Hyperbolic.Turnover.exists_conj_triple`: triples with equal Gram matrices and equal traces of
  the product are conjugate.
* `Hyperbolic.Turnover.trace_mul_mul_sq`: the square of that trace is four times the determinant.
-/

open Matrix

noncomputable section

namespace Hyperbolic

namespace Turnover

/-- The form `-tr (XY) / 2` on matrices of size two. -/
def dot (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := -(X * Y).trace / 2

variable {A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℂ}

/-- The lower right entry of a traceless matrix. -/
theorem apply_one_one (hA : A.trace = 0) : A 1 1 = -A 0 0 := by
  rw [trace_fin_two] at hA
  linear_combination hA

/-- The form in coordinates. -/
theorem dot_eq (hA : A.trace = 0) (hB : B.trace = 0) :
    dot A B = -A 0 0 * B 0 0 - (A 0 1 * B 1 0 + A 1 0 * B 0 1) / 2 := by
  simp only [dot, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, apply_one_one hA,
    apply_one_one hB]
  ring

/-- The form is symmetric. -/
theorem dot_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : dot X Y = dot Y X := by
  rw [dot, dot, trace_mul_comm]

/-- The form changes sign with its right argument. -/
theorem dot_neg_right (X Y : Matrix (Fin 2) (Fin 2) ℂ) : dot X (-Y) = -dot X Y := by
  simp [dot, neg_div]

/-- The form changes sign with its left argument. -/
theorem dot_neg_left (X Y : Matrix (Fin 2) (Fin 2) ℂ) : dot (-X) Y = -dot X Y := by
  simp [dot, neg_div]

/-- Conjugation by an invertible matrix keeps the form. -/
theorem dot_conj {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsUnit P.det)
    (hA : P * A = A' * P) (hB : P * B = B' * P) : dot A' B' = dot A B := by
  have hA' : A' = P * A * P⁻¹ := by rw [hA, mul_assoc, mul_nonsing_inv _ hP, mul_one]
  have hB' : B' = P * B * P⁻¹ := by rw [hB, mul_assoc, mul_nonsing_inv _ hP, mul_one]
  have : A' * B' = P * (A * B) * P⁻¹ := by
    rw [hA', hB', show P * A * P⁻¹ * (P * B * P⁻¹) = P * A * (P⁻¹ * P) * B * P⁻¹ by
      simp only [mul_assoc], nonsing_inv_mul _ hP]
    simp only [mul_one, mul_assoc]
  rw [dot, dot, this, trace_mul_comm, ← mul_assoc, nonsing_inv_mul _ hP, one_mul]

/-- The first matrix of the normal form of a pair with the eigenvalue `μ`. -/
def pairFormFst (μ d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![μ, -2 * d; 0, -μ]

/-- The second matrix of the normal form of a pair. -/
def pairFormSnd (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -q; 1, 0]

/-- A pair with nonzero Gram determinant is conjugate to its normal form. -/
theorem exists_pairForm (hA : A.trace = 0) (hB : B.trace = 0) {μ : ℂ} (hμ : μ ^ 2 = -dot A A)
    (h : dot A B ^ 2 ≠ dot A A * dot B B) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ A * P = P * pairFormFst μ (dot A B) ∧
      B * P = P * pairFormSnd (dot B B) := by
  -- an eigenvector `(u, v)` of `A`
  obtain ⟨u, v, huv, hu, hv⟩ : ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
      A 0 0 * u + A 0 1 * v = μ * u ∧ A 1 0 * u - A 0 0 * v = μ * v := by
    rw [dot_eq hA hA] at hμ
    by_cases h1 : A 0 1 = 0
    · by_cases h2 : μ = A 0 0
      · by_cases h3 : A 0 0 = 0
        · by_cases h4 : A 1 0 = 0
          · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h2], by simp [h4, h2, h3]⟩
          · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h1], by simp [h2, h3]⟩
        · exact ⟨2 * A 0 0, A 1 0, Or.inl (by simpa using h3), by simp [h1, h2],
            by rw [h2]; ring⟩
      · have : μ = -A 0 0 := by
          have : (μ - A 0 0) * (μ + A 0 0) = 0 := by rw [h1] at hμ; linear_combination hμ
          rcases mul_eq_zero.1 this with e | e
          · exact absurd (sub_eq_zero.1 e) h2
          · linear_combination e
        exact ⟨0, 1, Or.inr one_ne_zero, by simp [h1], by rw [this]; ring⟩
    · exact ⟨A 0 1, μ - A 0 0, Or.inl h1, by ring, by linear_combination -hμ⟩
  refine ⟨!![u, B 0 0 * u + B 0 1 * v; v, B 1 0 * u - B 0 0 * v], ?_, ?_, ?_⟩
  · intro hdet
    rw [det_fin_two_of] at hdet
    apply h
    -- the eigenvector is one of `B`
    obtain ⟨l, hl1, hl2⟩ : ∃ l, B 0 0 * u + B 0 1 * v = l * u ∧
        B 1 0 * u - B 0 0 * v = l * v := by
      by_cases h1 : u = 0
      · have hv0 : v ≠ 0 := huv.resolve_left fun h => h h1
        refine ⟨(B 1 0 * u - B 0 0 * v) / v, ?_, by field_simp⟩
        subst h1
        have : (B 0 1 * v) * v = 0 := by linear_combination -hdet
        simp [mul_eq_zero, hv0] at this
        simp [this]
      · exact ⟨(B 0 0 * u + B 0 1 * v) / u, by field_simp,
          by field_simp; linear_combination hdet⟩
    rw [dot_eq hA hB, dot_eq hA hA, dot_eq hB hB]
    rw [dot_eq hA hA] at hμ
    rcases huv with h0 | h0
    · have e1 : (μ * l + (-A 0 0 * B 0 0 - (A 0 1 * B 1 0 + A 1 0 * B 0 1) / 2)) * u = 0 := by
        linear_combination -(1 / 2 : ℂ) * (B 0 0 * hu + B 0 1 * hv + A 0 0 * hl1 + A 0 1 * hl2) -
          (l / 2) * hu - (μ / 2) * hl1
      have e3 : (l ^ 2 + (-B 0 0 * B 0 0 - (B 0 1 * B 1 0 + B 1 0 * B 0 1) / 2)) * u = 0 := by
        linear_combination -(B 0 0 + l) * hl1 - B 0 1 * hl2
      have e1' := (mul_eq_zero.1 e1).resolve_right h0
      have e3' := (mul_eq_zero.1 e3).resolve_right h0
      linear_combination (-A 0 0 * B 0 0 - (A 0 1 * B 1 0 + A 1 0 * B 0 1) / 2 - μ * l) * e1' +
        μ ^ 2 * e3' + (B 0 0 * B 0 0 + (B 0 1 * B 1 0 + B 1 0 * B 0 1) / 2) * hμ
    · have e1 : (μ * l + (-A 0 0 * B 0 0 - (A 0 1 * B 1 0 + A 1 0 * B 0 1) / 2)) * v = 0 := by
        linear_combination -(1 / 2 : ℂ) * (B 1 0 * hu - B 0 0 * hv + A 1 0 * hl1 - A 0 0 * hl2) -
          (l / 2) * hv - (μ / 2) * hl2
      have e3 : (l ^ 2 + (-B 0 0 * B 0 0 - (B 0 1 * B 1 0 + B 1 0 * B 0 1) / 2)) * v = 0 := by
        linear_combination (B 0 0 - l) * hl2 - B 1 0 * hl1
      have e1' := (mul_eq_zero.1 e1).resolve_right h0
      have e3' := (mul_eq_zero.1 e3).resolve_right h0
      linear_combination (-A 0 0 * B 0 0 - (A 0 1 * B 1 0 + A 1 0 * B 0 1) / 2 - μ * l) * e1' +
        μ ^ 2 * e3' + (B 0 0 * B 0 0 + (B 0 1 * B 1 0 + B 1 0 * B 0 1) / 2) * hμ
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairFormFst, Matrix.mul_apply, Fin.sum_univ_two, apply_one_one hA, dot_eq hA hB]
    · linear_combination hu
    · linear_combination -B 0 0 * hu - B 0 1 * hv
    · linear_combination hv
    · linear_combination -B 1 0 * hu + B 0 0 * hv
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairFormSnd, Matrix.mul_apply, Fin.sum_univ_two, apply_one_one hB, dot_eq hB hB] <;>
      ring

/-- An invertible intertwiner can be scaled into `SL(2, ℂ)`. -/
theorem exists_specialLinear_smul {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.det ≠ 0) :
    ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (r : ℂ),
      (g : Matrix (Fin 2) (Fin 2) ℂ) = r • P := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self P.det
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hP (by rw [hs, mul_zero])
  exact ⟨⟨s⁻¹ • P, by rw [det_smul, Fintype.card_fin, hs]; field_simp⟩, s⁻¹, rfl⟩

/-- **Pairs with equal Gram matrices** of nonzero determinant are conjugate. -/
theorem exists_conj_pair (hA : A.trace = 0) (hB : B.trace = 0) (hA' : A'.trace = 0)
    (hB' : B'.trace = 0) (hAA : dot A' A' = dot A A) (hBB : dot B' B' = dot B B)
    (hAB : dot A' B' = dot A B) (h : dot A B ^ 2 ≠ dot A A * dot B B) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) * A = A' * g ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) * B = B' * g := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-dot A A) two_pos
  obtain ⟨P, hP, hPA, hPB⟩ := exists_pairForm hA hB hμ h
  obtain ⟨Q, hQ, hQA, hQB⟩ := exists_pairForm hA' hB' (hAA ▸ hμ) (by rw [hAA, hBB, hAB]; exact h)
  rw [hAB] at hQA
  rw [hBB] at hQB
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  have key : ∀ X Y N : Matrix (Fin 2) (Fin 2) ℂ, X * P = P * N → Y * Q = Q * N →
      Q * P⁻¹ * X = Y * (Q * P⁻¹) := fun X Y N hX hY => by
    have : P⁻¹ * X = N * P⁻¹ := by
      calc P⁻¹ * X = P⁻¹ * (X * P) * P⁻¹ := by
            rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one]
        _ = _ := by rw [hX, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
    rw [mul_assoc, this, ← mul_assoc, ← hY, mul_assoc]
  obtain ⟨g, r, hg⟩ := exists_specialLinear_smul (P := Q * P⁻¹)
    (by rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']; exact mul_ne_zero hQ (inv_ne_zero hP))
  exact ⟨g, by rw [hg, smul_mul_assoc, key A A' _ hPA hQA, mul_smul_comm],
    by rw [hg, smul_mul_assoc, key B B' _ hPB hQB, mul_smul_comm]⟩

/-- The cross product of two matrices: the traceless part of their product. -/
def cross (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A * B + dot A B • 1

/-- The cross product is traceless. -/
theorem trace_cross (A B : Matrix (Fin 2) (Fin 2) ℂ) : (cross A B).trace = 0 := by
  simp [cross, dot, trace_add, trace_smul]

/-- The cross product against a third vector is the trace of the product of the three. -/
theorem dot_cross_left (hC : C.trace = 0) :
    dot (cross A B) C = -(A * B * C).trace / 2 := by
  simp [dot, cross, add_mul, trace_add, trace_smul, hC]

/-- A vector is determined by its products with a nondegenerate pair and their cross product. -/
theorem eq_of_dot_eq (hA : A.trace = 0) (hB : B.trace = 0) (hC : C.trace = 0) (hC' : C'.trace = 0)
    (h : dot A B ^ 2 ≠ dot A A * dot B B) (h1 : dot A C = dot A C') (h2 : dot B C = dot B C')
    (h3 : (A * B * C).trace = (A * B * C').trace) : C = C' := by
  have ht := dot_cross_left (A := A) (B := B) hC
  rw [h3, ← dot_cross_left hC'] at ht
  rw [dot_eq hA hC, dot_eq hA hC'] at h1
  rw [dot_eq hB hC, dot_eq hB hC'] at h2
  rw [dot_eq (trace_cross A B) hC, dot_eq (trace_cross A B) hC'] at ht
  rw [dot_eq hA hB, dot_eq hA hA, dot_eq hB hB] at h
  simp only [cross, dot_eq hA hB, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq, apply_one_one hA, apply_one_one hB, smul_eq_mul,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero] at ht
  set a := A 0 0; set b := A 0 1; set c := A 1 0
  set p := B 0 0; set q := B 0 1; set r := B 1 0
  set x := C 0 0 - C' 0 0 with hx
  set y := C 0 1 - C' 0 1 with hy
  set z := C 1 0 - C' 1 0 with hz
  have e1 : -a * x - (b * z + c * y) / 2 = 0 := by rw [hx, hy, hz]; linear_combination h1
  have e2 : -p * x - (q * z + r * y) / 2 = 0 := by rw [hx, hy, hz]; linear_combination h2
  have e3 : -((b * r - c * q) / 2) * x - ((a * q - b * p) * z + (c * p - a * r) * y) / 2 = 0 := by
    rw [hx, hy, hz]; linear_combination ht
  have hd : (b * r - c * q) ^ 2 + 4 * (a * q - b * p) * (c * p - a * r) ≠ 0 := fun e =>
    h (by linear_combination (1 / 4 : ℂ) * e)
  have hxz : x = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (-2 : ℂ) * (q * (c * p - a * r) - r * (a * q - b * p)) * e1 -
      2 * (c * (a * q - b * p) - b * (c * p - a * r)) * e2 - 2 * (b * r - c * q) * e3
  have hzz : z = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (-2 : ℂ) * (r * (b * r - c * q) - 2 * p * (c * p - a * r)) * e1 -
      2 * (2 * a * (c * p - a * r) - c * (b * r - c * q)) * e2 - 4 * (c * p - a * r) * e3
  have hyz : y = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hd
    linear_combination (-2 : ℂ) * (2 * p * (a * q - b * p) - q * (b * r - c * q)) * e1 -
      2 * (b * (b * r - c * q) - 2 * a * (a * q - b * p)) * e2 - 4 * (a * q - b * p) * e3
  ext i j
  fin_cases i <;> fin_cases j
  · exact sub_eq_zero.1 hxz
  · exact sub_eq_zero.1 hyz
  · exact sub_eq_zero.1 hzz
  · simp only [Fin.mk_one, apply_one_one hC, apply_one_one hC']
    exact congrArg Neg.neg (sub_eq_zero.1 hxz)

/-- The square of the trace of the product is four times the Gram determinant. -/
theorem trace_mul_mul_sq (hA : A.trace = 0) (hB : B.trace = 0) (hC : C.trace = 0) :
    (A * B * C).trace ^ 2 = 4 * (dot A A * dot B B * dot C C + 2 * dot A B * dot A C * dot B C -
      dot A A * dot B C ^ 2 - dot B B * dot A C ^ 2 - dot C C * dot A B ^ 2) := by
  rw [dot_eq hA hA, dot_eq hB hB, dot_eq hC hC, dot_eq hA hB, dot_eq hA hC, dot_eq hB hC]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, apply_one_one hA,
    apply_one_one hB, apply_one_one hC]
  ring

/-- **Triples with equal Gram matrices and equal traces of the product** are conjugate. -/
theorem exists_conj_triple (hA : A.trace = 0) (hB : B.trace = 0) (hC : C.trace = 0)
    (hA' : A'.trace = 0) (hB' : B'.trace = 0) (hC' : C'.trace = 0)
    (hAA : dot A' A' = dot A A) (hBB : dot B' B' = dot B B) (hAB : dot A' B' = dot A B)
    (hAC : dot A' C' = dot A C) (hBC : dot B' C' = dot B C)
    (h : dot A B ^ 2 ≠ dot A A * dot B B)
    (ht : (A' * B' * C').trace = (A * B * C).trace) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) * A = A' * g ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) * B = B' * g ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) * C = C' * g := by
  obtain ⟨g, hgA, hgB⟩ := exists_conj_pair hA hB hA' hB' hAA hBB hAB h
  refine ⟨g, hgA, hgB, ?_⟩
  have hu : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ).det := by rw [g.det_coe]; exact isUnit_one
  set P : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hconj : P * C = (P * C * P⁻¹) * P := by rw [mul_assoc, nonsing_inv_mul _ hu, mul_one]
  suffices e : P * C * P⁻¹ = C' by rw [← e]; exact hconj
  have hXt : (P * C * P⁻¹).trace = 0 := by
    rw [trace_mul_comm, ← mul_assoc, nonsing_inv_mul _ hu, one_mul, hC]
  refine eq_of_dot_eq hA' hB' hXt hC' (by rw [hAA, hBB, hAB]; exact h) ?_ ?_ ?_
  · rw [dot_conj hu hgA hconj, hAC]
  · rw [dot_conj hu hgB hconj, hBC]
  · have h2 : A' * B' * (P * C * P⁻¹) = P * (A * B * C) * P⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc A', ← hgB, ← mul_assoc A', ← hgA]
      simp only [mul_assoc]
    rw [h2, trace_mul_comm, ← mul_assoc, nonsing_inv_mul _ hu, one_mul, ht]

end Turnover

end Hyperbolic
