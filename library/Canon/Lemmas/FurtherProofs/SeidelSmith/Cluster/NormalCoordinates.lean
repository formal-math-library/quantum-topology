import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.BlockSphere

/-!
# Normal coordinates of singular matrices

The singular matrices with given diagonal blocks for a projection of rank one are determined by two
numbers, which depend on the choice of two fixed matrices.

## Main results

* `SeidelSmith.exists_trace_ne_zero`: the choice of the two matrices.
* `SeidelSmith.eq_normal_coordinates`: the singular matrix from the two numbers.
-/

open Matrix FurtherProofs.SeidelSmith

noncomputable section

namespace SeidelSmith

variable {P B C m : Matrix (Fin 2) (Fin 2) ℂ}

/-- For a projection of rank one there are matrices whose mixed blocks are not orthogonal. -/
theorem exists_trace_ne_zero (h0 : P ≠ 0) (h1 : 1 - P ≠ 0) :
    ∃ B C : Matrix (Fin 2) (Fin 2) ℂ, (P * B * (1 - P) * C).trace ≠ 0 := by
  obtain ⟨k, i, hki⟩ : ∃ k i, P k i ≠ 0 := by
    by_contra! h
    exact h0 (Matrix.ext h)
  obtain ⟨j, l, hjl⟩ : ∃ j l, (1 - P) j l ≠ 0 := by
    by_contra! h
    exact h1 (Matrix.ext h)
  refine ⟨Matrix.single i j 1, Matrix.single l k 1, ?_⟩
  have h : ∀ b ≠ j, (P * Matrix.single i j (1 : ℂ)) k b = 0 := fun b hb =>
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hb _
  rw [Matrix.trace_mul_single, Matrix.mul_apply, Finset.sum_eq_single j
    (fun b _ hb => by rw [h b hb, zero_mul]) fun h => absurd (Finset.mem_univ j) h,
    Matrix.mul_single_apply_same]
  simpa using ⟨hki, hjl⟩

section RankOne

variable (htr : P.trace = 1) (hdet : P.det = 0)
include htr hdet

/-- The complementary projection has determinant zero. -/
theorem det_one_sub : (1 - P).det = 0 := by
  have h := det_smul_add_smul_add htr hdet 1 0 0
  simpa using h

/-- The upper mixed blocks are multiples of one of them. -/
theorem smul_upper_block (B C m : Matrix (Fin 2) (Fin 2) ℂ) :
    (P * B * (1 - P) * C).trace • (P * m * (1 - P)) =
      (P * m * (1 - P) * C).trace • (P * B * (1 - P)) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 := mul_mul_of_det_eq_zero (det_one_sub htr hdet) (C * P * B)
  have h2 := mul_mul_of_det_eq_zero hdet (m * (1 - P) * C)
  have h3 : (P * B * (1 - P) * C).trace = ((1 - P) * (C * P * B)).trace := by
    rw [Matrix.mul_assoc _ (1 - P), Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  have h4 : (P * m * (1 - P) * C).trace = (P * (m * (1 - P) * C)).trace := by
    simp only [Matrix.mul_assoc]
  rw [h3, h4]
  calc ((1 - P) * (C * P * B)).trace • (P * m * (1 - P)) =
        P * m * (((1 - P) * (C * P * B)).trace • (1 - P)) := by rw [Matrix.mul_smul]
    _ = P * (m * (1 - P) * C) * P * (B * (1 - P)) := by
        rw [← h1]
        simp only [Matrix.mul_assoc]
    _ = (P * (m * (1 - P) * C)).trace • (P * B * (1 - P)) := by
        rw [h2, Matrix.smul_mul, ← Matrix.mul_assoc P B]

/-- The lower mixed blocks are multiples of one of them. -/
theorem smul_lower_block (B C m : Matrix (Fin 2) (Fin 2) ℂ) :
    (P * B * (1 - P) * C).trace • ((1 - P) * m * P) =
      ((1 - P) * m * P * B).trace • ((1 - P) * C * P) := by
  have h := smul_upper_block (P := 1 - P) (by
    rw [Matrix.trace_sub, htr, Matrix.trace_one, Fintype.card_fin]
    norm_num) (det_one_sub htr hdet) C B m
  rw [sub_sub_cancel] at h
  rw [← h, Matrix.mul_assoc (P * B), Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The trace of a product of mixed blocks. -/
theorem trace_upper_mul_lower (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (P * B * (1 - P) * ((1 - P) * C * P)).trace = (P * B * (1 - P) * C).trace := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hR := one_sub_mul_one_sub hP
  calc (P * B * (1 - P) * ((1 - P) * C * P)).trace =
        (P * (B * ((1 - P) * (1 - P)) * C * P)).trace := by simp only [Matrix.mul_assoc]
    _ = (B * (1 - P) * C * (P * P)).trace := by
        rw [Matrix.trace_mul_comm, hR]
        simp only [Matrix.mul_assoc]
    _ = (P * B * (1 - P) * C).trace := by
        rw [hP, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]

/-- The trace of the product of the mixed blocks of a singular matrix. -/
theorem trace_mixed_mul_mixed (hm : m.det = 0) :
    (P * m * (1 - P) * ((1 - P) * m * P)).trace = ((1 - P) * m).trace * (P * m).trace := by
  have h1 := mul_mul_of_det_eq_zero hm 1
  have h2 := mul_mul_of_det_eq_zero hdet m
  rw [Matrix.mul_one] at h1
  rw [trace_upper_mul_lower htr hdet, Matrix.mul_sub, Matrix.mul_one, h2, Matrix.sub_mul,
    Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, smul_eq_mul, smul_eq_mul]
  ring

/-- **A singular matrix from two numbers.** -/
theorem eq_normal_coordinates (hm : m.det = 0) (hτ : (P * B * (1 - P) * C).trace ≠ 0)
    (he : (P * m).trace ≠ 0) {x y : ℂ} (hx : x = (P * m * (1 - P) * C).trace / (P * m).trace)
    (hy : y = ((1 - P) * m * P * B).trace / (P * B * (1 - P) * C).trace) :
    ((1 - P) * m).trace = x * y ∧ m = (x * y) • (1 - P) + (P * m).trace • P +
      (x * (P * m).trace / (P * B * (1 - P) * C).trace) • (P * B * (1 - P)) +
        y • ((1 - P) * C * P) := by
  have hb := smul_upper_block htr hdet B C m
  have hu := smul_lower_block htr hdet B C m
  have h1 := trace_mixed_mul_mixed htr hdet hm
  have h2 := trace_upper_mul_lower htr hdet B C
  set τ := (P * B * (1 - P) * C).trace
  set e := (P * m).trace
  have h3 : τ * (τ * (((1 - P) * m).trace * e)) =
      (P * m * (1 - P) * C).trace * (((1 - P) * m * P * B).trace * τ) := by
    have h3 := congrArg Matrix.trace (congrArg₂ (· * ·) hb hu)
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h1, h2] at h3
    linear_combination h3
  have h4 : ((1 - P) * m).trace = x * y := by
    rw [hx, hy]
    field_simp
    refine mul_left_cancel₀ hτ ?_
    linear_combination h3
  refine ⟨h4, ?_⟩
  have h5 : P * m * (1 - P) = (x * e / τ) • (P * B * (1 - P)) := by
    rw [hx, div_mul_cancel₀ _ he, div_eq_inv_mul, mul_smul, ← hb, inv_smul_smul₀ hτ]
  have h6 : (1 - P) * m * P = y • ((1 - P) * C * P) := by
    rw [hy, div_eq_inv_mul, mul_smul, ← hu, inv_smul_smul₀ hτ]
  conv_lhs => rw [eq_blocks htr hdet m, h4, h5, h6]
  rw [add_assoc, add_assoc, add_assoc]

end RankOne

end SeidelSmith
