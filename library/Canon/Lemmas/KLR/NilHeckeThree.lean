/-
The nilHecke ring on three strands: the identity as a sum of six orthogonal idempotents.
-/
import Canon.Lemmas.KLR.NilIdempotent

/-!
# The nilHecke ring on three strands

Let `X 0`, `X 1`, `X 2` and `T 0`, `T 1` be elements of a ring with the relations of the
nilHecke ring on three strands (`KLRAlgebra.IsNilHecke`), and let `L = T 0 * T 1 * T 0` be the
longest word in the crossings. The Schubert polynomials `u = (1, X 0, X 0 + X 1, X 0 ^ 2,
X 0 X 1, X 0 ^ 2 X 1)` and the dual basis `v = (-X 1 X 2 ^ 2, X 2 ^ 2, X 1 X 2, -X 2,
-(X 1 + X 2), 1)` satisfy `L * v i * u j * L = δ_ij L`
(`KLRAlgebra.IsNilHecke.nilLong_mul_schubertDual_mul_schubert_mul_nilLong`) and
`∑ i, u i * L * v i = 1` (`KLRAlgebra.IsNilHecke.sum_schubert_mul_nilLong_mul_schubertDual`):
the six elements `u i * L * v i` are orthogonal idempotents with sum one, which is the
decomposition of the regular module of the nilHecke ring on three strands into six copies of
the module of polynomials. Both identities are checked by rewriting with the relations
(`KLRAlgebra.IsNilHecke.three_rules`) to the normal form in which the dots are sorted and
stand on the left of reduced words in the crossings. With the staircase of dots `S`, for
which `S * L` is an idempotent, the elements `u i * L` and `S * L * v i` factor the six
idempotents through `S * L` (`KLRAlgebra.IsNilHecke.nilStair_mul_nilLong_mul_schubertDual_mul`,
`KLRAlgebra.IsNilHecke.sum_schubert_mul_nilLong_mul`).
-/

namespace KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A}

/-- The Schubert polynomials in three variables, a basis of the polynomials over the symmetric
polynomials: `1`, `X 0`, `X 0 + X 1`, `X 0 ^ 2`, `X 0 X 1`, `X 0 ^ 2 X 1`. -/
def schubert (X : ℕ → A) : Fin 6 → A :=
  ![1, X 0, X 0 + X 1, X 0 * X 0, X 0 * X 1, X 0 * X 0 * X 1]

/-- The basis dual to the Schubert polynomials for the pairing given by the longest word:
`-X 1 X 2 ^ 2`, `X 2 ^ 2`, `X 1 X 2`, `-X 2`, `-(X 1 + X 2)`, `1`. -/
def schubertDual (X : ℕ → A) : Fin 6 → A :=
  ![-(X 1 * X 2 * X 2), X 2 * X 2, X 1 * X 2, -X 2, -(X 1 + X 2), 1]

/-- The longest word in the crossings on three strands is `T 0 * T 1 * T 0`. -/
theorem nilLong_three (T : ℕ → A) : nilLong T 3 = T 0 * (T 1 * T 0) := by
  simp [nilLong, nilCyc]

namespace IsNilHecke

/-- The relations of the nilHecke ring on three strands as rewriting rules that move the
crossings to the right of the dots, sort the dots and reduce the words in the crossings, in
front of any element `z`. -/
theorem three_rules (h : IsNilHecke X T 3) (z : A) :
    T 0 * (X 0 * z) = X 1 * (T 0 * z) + z ∧ T 0 * (X 1 * z) = X 0 * (T 0 * z) - z ∧
      T 0 * (X 2 * z) = X 2 * (T 0 * z) ∧ T 1 * (X 1 * z) = X 2 * (T 1 * z) + z ∧
      T 1 * (X 2 * z) = X 1 * (T 1 * z) - z ∧ T 1 * (X 0 * z) = X 0 * (T 1 * z) ∧
      T 0 * (T 0 * z) = 0 ∧ T 1 * (T 1 * z) = 0 ∧
      T 1 * (T 0 * (T 1 * z)) = T 0 * (T 1 * (T 0 * z)) ∧ X 1 * (X 0 * z) = X 0 * (X 1 * z) ∧
      X 2 * (X 0 * z) = X 0 * (X 2 * z) ∧ X 2 * (X 1 * z) = X 1 * (X 2 * z) := by
  have h00 := h.cross_dot_lo 0 (by norm_num)
  have h01 := h.dot_cross_lo 0 (by norm_num)
  have h02 := h.cross_dot 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := h.cross_dot_lo 1 (by norm_num)
  have h12 := h.dot_cross_lo 1 (by norm_num)
  have h10 := h.cross_dot 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := h.braid 0 (by norm_num)
  simp only [zero_add, Nat.reduceAdd] at h00 h01 h11 h12 hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, h00, add_mul, one_mul, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, h01, add_mul, one_mul, add_sub_cancel_right]
  · rw [← mul_assoc, h02, mul_assoc]
  · rw [← mul_assoc, h11, add_mul, one_mul, mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, h12, add_mul, one_mul, add_sub_cancel_right]
  · rw [← mul_assoc, h10, mul_assoc]
  · rw [← mul_assoc, h.cross_sq 0 (by norm_num), zero_mul]
  · rw [← mul_assoc, h.cross_sq 1 (by norm_num), zero_mul]
  · rw [← mul_assoc (T 0), ← mul_assoc (T 1), ← mul_assoc (T 1), ← hb, mul_assoc, mul_assoc]
  · rw [← mul_assoc, h.dot_comm 1 0 (by norm_num) (by norm_num), mul_assoc]
  · rw [← mul_assoc, h.dot_comm 2 0 (by norm_num) (by norm_num), mul_assoc]
  · rw [← mul_assoc, h.dot_comm 2 1 (by norm_num) (by norm_num), mul_assoc]

/-- In the nilHecke ring on three strands, with `L` the longest word in the crossings:
`L * v i * u j * L` is `L` for `i = j` and zero otherwise, for the Schubert polynomials `u j`
and the dual basis `v i`. -/
theorem nilLong_mul_schubertDual_mul_schubert_mul_nilLong (h : IsNilHecke X T 3) (i j : Fin 6) :
    nilLong T 3 * schubertDual X i * schubert X j * nilLong T 3 =
      if i = j then nilLong T 3 else 0 := by
  have r := h.three_rules
  have r1 := r 1
  simp only [mul_one] at r1
  rw [nilLong_three]
  fin_cases i <;> fin_cases j <;>
    simp only [schubert, schubertDual, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, if_true,
      if_false, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, mul_neg,
      neg_mul, neg_zero, neg_neg, r, r1] <;> try abel

/-- In the nilHecke ring on three strands, with `L` the longest word in the crossings, the
sum of the six elements `u i * L * v i` is one. -/
theorem sum_schubert_mul_nilLong_mul_schubertDual (h : IsNilHecke X T 3) :
    ∑ i, schubert X i * nilLong T 3 * schubertDual X i = 1 := by
  have r := h.three_rules
  have r1 := r 1
  simp only [mul_one] at r1
  rw [nilLong_three, Fin.sum_univ_six]
  simp only [schubert, schubertDual, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_assoc, mul_add, add_mul, mul_sub, mul_one, one_mul, mul_zero,
    zero_add, sub_zero, zero_sub, mul_neg, r, r1]
  abel

/-- In the nilHecke ring on three strands, with `L` the longest word in the crossings and `S`
the staircase of dots: `(S * L * v i) * (u j * L)` is the idempotent `S * L` for `i = j` and
zero otherwise. -/
theorem nilStair_mul_nilLong_mul_schubertDual_mul (h : IsNilHecke X T 3) (i j : Fin 6) :
    nilStair X 3 * nilLong T 3 * schubertDual X i * (schubert X j * nilLong T 3) =
      if i = j then nilStair X 3 * nilLong T 3 else 0 := by
  have e : nilStair X 3 * nilLong T 3 * schubertDual X i * (schubert X j * nilLong T 3) =
      nilStair X 3 * (nilLong T 3 * schubertDual X i * schubert X j * nilLong T 3) := by
    simp only [mul_assoc]
  rw [e, h.nilLong_mul_schubertDual_mul_schubert_mul_nilLong i j, mul_ite, mul_zero]

/-- In the nilHecke ring on three strands, with `L` the longest word in the crossings and `S`
the staircase of dots, the sum of the six elements `(u i * L) * (S * L * v i)` is one. -/
theorem sum_schubert_mul_nilLong_mul (h : IsNilHecke X T 3) :
    ∑ i, schubert X i * nilLong T 3 * (nilStair X 3 * nilLong T 3 * schubertDual X i) = 1 := by
  have hLSL := h.mul_nilStair_mul_nilLong (le_refl 3) (nilLong T 3)
    fun a ha => h.nilLong_mul_cross ha (le_refl 3)
  rw [← h.sum_schubert_mul_nilLong_mul_schubertDual]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : schubert X i * nilLong T 3 * (nilStair X 3 * nilLong T 3 * schubertDual X i) =
      schubert X i * (nilLong T 3 * nilStair X 3 * nilLong T 3) * schubertDual X i := by
    simp only [mul_assoc]
  rw [e, hLSL]

end IsNilHecke

end KLRAlgebra
