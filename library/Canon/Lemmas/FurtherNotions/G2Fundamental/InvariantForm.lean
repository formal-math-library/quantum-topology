/-
An invariant form on the long fundamental module of `U_q(g_2)`.
-/
import Canon.Lemmas.FurtherNotions.G2Fundamental.Irreducible

/-!
# An invariant form on the long fundamental module

The form pairs opposite weights.  It is invariant under the generators of `U_q(g_2)` and
non-degenerate, so the module is self-dual.

## Main results

* `FurtherNotions.G2Fundamental.formMatrix_E`, `formMatrix_F`, `formMatrix_K`: invariance.
* `FurtherNotions.G2Fundamental.eq_zero_of_vecMul_formMatrix`: the form is non-degenerate.
-/

namespace FurtherNotions.G2Fundamental

open Matrix QuantumGroup

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The matrix of an invariant form. -/
def formMatrix : Matrix (Fin 14) (Fin 14) K :=
  single 0 13 1 + single 1 12 (-(q : K)⁻¹ ^ 3) + single 2 11 (qInt q 3 * (q : K)⁻¹ ^ 6) +
    single 3 10 (-(qInt q 3 * (q : K)⁻¹ ^ 7)) + single 4 8 (qInt q 3 * (q : K)⁻¹ ^ 10) +
    single 5 9 ((q : K)⁻¹ ^ 6) + single 6 6 (-(qInt q 2 * qInt q 3 * (q : K)⁻¹ ^ 12)) +
    single 6 7 (-(qInt q 3 * (q : K)⁻¹ ^ 12)) + single 7 6 (-(qInt q 3 * (q : K)⁻¹ ^ 12)) +
    single 7 7 (-(qInt (q ^ 3) 2 * (q : K)⁻¹ ^ 12)) + single 8 4 (qInt q 3 * (q : K)⁻¹ ^ 12) +
    single 9 5 ((q : K)⁻¹ ^ 12) + single 10 3 (-(qInt q 3 * (q : K)⁻¹ ^ 15)) +
    single 11 2 (qInt q 3 * (q : K)⁻¹ ^ 16) + single 12 1 (-(q : K)⁻¹ ^ 15) +
    single 13 0 ((q : K)⁻¹ ^ 18)

section Single

variable {n : ℕ} (i j : Fin n) (c : K)

/-- A matrix unit times a diagonal matrix. -/
theorem single_mul_diagonal (d : Fin n → K) : single i j c * diagonal d = single i j (c * d j) := by
  ext a b
  rw [Matrix.mul_diagonal]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]

/-- A diagonal matrix times a matrix unit. -/
theorem diagonal_mul_single (d : Fin n → K) : diagonal d * single i j c = single i j (d i * c) := by
  ext a b
  rw [Matrix.diagonal_mul]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]

/-- A row vector times a matrix unit. -/
theorem vecMul_single_eq (x : Fin n → K) : x ᵥ* single i j c = Pi.single j (x i * c) := by
  rw [← Matrix.mulVec_transpose, Matrix.transpose_single, Matrix.single_mulVec_eq, mul_comm,
    ← Pi.single_smul, smul_eq_mul, mul_one]

variable (K n) in
/-- Matrix units are the multiples of fixed matrices. -/
theorem exists_single_eq_smul : ∃ u : Fin n → Fin n → Matrix (Fin n) (Fin n) K,
    ∀ i j c, single i j c = c • u i j :=
  ⟨fun i j => single i j 1, fun i j c => by simp⟩

end Single

/-- The form is invariant under `E i`. -/
theorem formMatrix_E (i : Fin 2) :
    (e q i)ᵀ * formMatrix q * weightTorus CartanDatum.typeG2 q weight i =
      -(formMatrix q * e q i) := by
  have hd : CartanDatum.typeG2.d 0 = 1 ∧ CartanDatum.typeG2.d 1 = 3 := by decide
  obtain ⟨u, hu⟩ := exists_single_eq_smul K 14
  rw [weightTorus]
  fin_cases i <;> simp [e, formMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add,
    single_mul_diagonal, weight, hd] <;> simp only [hu] <;> match_scalars <;> field_simp

/-- The form is invariant under `F i`. -/
theorem formMatrix_F (i : Fin 2) :
    (f q i)ᵀ * formMatrix q =
      -(formMatrix q * weightTorus CartanDatum.typeG2 q weight i * f q i) := by
  have hd : CartanDatum.typeG2.d 0 = 1 ∧ CartanDatum.typeG2.d 1 = 3 := by decide
  obtain ⟨u, hu⟩ := exists_single_eq_smul K 14
  rw [weightTorus]
  fin_cases i <;> simp [f, formMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add,
    single_mul_diagonal, weight, hd] <;> simp only [hu] <;> match_scalars <;> field_simp

/-- The form is invariant under `K i`. -/
theorem formMatrix_K (i : Fin 2) :
    (weightTorus CartanDatum.typeG2 q weight i)ᵀ * formMatrix q *
      weightTorus CartanDatum.typeG2 q weight i = formMatrix q := by
  have hd : CartanDatum.typeG2.d 0 = 1 ∧ CartanDatum.typeG2.d 1 = 3 := by decide
  obtain ⟨u, hu⟩ := exists_single_eq_smul K 14
  rw [weightTorus, Matrix.diagonal_transpose]
  fin_cases i <;> simp [formMatrix, Matrix.add_mul, Matrix.mul_add, single_mul_diagonal,
    diagonal_mul_single, weight, hd] <;> simp only [hu] <;> match_scalars <;> field_simp

/-- The form is non-degenerate. -/
theorem eq_zero_of_vecMul_formMatrix [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] (x : Fin 14 → K)
    (h : x ᵥ* formMatrix q = 0) : x = 0 := by
  have hn := qInt_three_ne_zero q
  have h' := fun a => congrFun h a
  simp [formMatrix, Matrix.vecMul_add, Fin.forall_fin_succ, hn, vecMul_single_eq] at h'
  obtain ⟨h13, h12, h11, h10, h8, h9, h67, h67', h4, h5, h3, h2, h1, h0⟩ := h'
  have hu : (q : K) ^ 12 * ((q : K) ^ 12)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ q.ne_zero)
  have h7 : x 7 + x 6 * qInt q 2 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hn
    linear_combination (-(q : K) ^ 12) * h67 -
      (x 6 * qInt q 2 * qInt q 3 + x 7 * qInt q 3) * hu
  have h6 : x 6 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (det_ne_zero q)
    linear_combination (q : K) ^ 12 * h67' + (x 6 * qInt q 3 + x 7 * qInt (q ^ 3) 2) * hu +
      qInt (q ^ 3) 2 * h7
  rw [h6, zero_mul, add_zero] at h7
  funext a
  fin_cases a <;> assumption

end

end FurtherNotions.G2Fundamental
