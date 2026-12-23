import Canon.Lemmas.FreeFermion.SpinMatrices
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The eigenbasis of the first spin matrix

In the basis of the vectors `spinVec j k`, `k ≤ 2 j`, the first spin matrix is diagonal with entries
`j - k`, the ladder matrices step by one with weights `√((k + 1) (2 j - k))`, and the reflection of
the window is diagonal with entries `(-1) ^ k`.
-/

namespace FreeFermion

open Matrix Finset

variable (j : ℕ)

/-- The eigenbasis as a matrix. -/
noncomputable def spinBasis : Matrix (Site j) (Fin (2 * j + 1)) ℂ :=
  Matrix.of fun i k => spinVec j k i

/-- The weight of a step in the eigenbasis. -/
noncomputable def stepWeight (k : ℕ) : ℝ := Real.sqrt (((k : ℝ) + 1) * (2 * j - k))

/-- The step from `k + 1` to `k`. -/
noncomputable def stepUp : Matrix (Fin (2 * j + 1)) (Fin (2 * j + 1)) ℂ :=
  Matrix.of fun k l => if (l : ℕ) = k + 1 then (stepWeight j k : ℂ) else 0

/-- A step weight is bounded below by `√(2 j)` away from the end. -/
lemma sqrt_le_stepWeight {k : ℕ} (hk : k < 2 * j) : Real.sqrt (2 * j) ≤ stepWeight j k := by
  refine Real.sqrt_le_sqrt ?_
  have h1 : (k : ℝ) + 1 ≤ 2 * j := by exact_mod_cast hk
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    (sub_nonneg.2 h1)]

/-- Different eigenvectors are orthogonal. -/
lemma spinVec_orth {k l : ℕ} (hk : k ≤ 2 * j) (hl : l ≤ 2 * j) (h : k ≠ l) :
    star (spinVec j k) ⬝ᵥ spinVec j l = 0 := by
  have hXh : (spinX j)ᴴ = spinX j := by
    simp [spinX, conjTranspose_smul, add_comm]
  have e : star (spinX j *ᵥ spinVec j k) ⬝ᵥ spinVec j l =
      star (spinVec j k) ⬝ᵥ spinX j *ᵥ spinVec j l := by
    rw [star_mulVec, hXh, dotProduct_mulVec]
  rw [(spinVec_spec j k hk).1, (spinVec_spec j l hl).1, star_smul, smul_dotProduct,
    dotProduct_smul] at e
  simp only [star_sub, star_natCast, smul_eq_mul] at e
  have hne : ((j : ℂ) - k) - ((j : ℂ) - l) ≠ 0 := by
    rw [sub_sub_sub_cancel_left, sub_ne_zero, Ne, Nat.cast_inj]
    exact fun hh => h hh.symm
  exact (mul_eq_zero.1 (show (((j : ℂ) - k) - ((j : ℂ) - l)) * (star (spinVec j k) ⬝ᵥ spinVec j l) = 0
    by rw [sub_mul, e, sub_self])).resolve_left hne

/-- The eigenbasis is orthonormal. -/
lemma spinBasis_isometry : (spinBasis j)ᴴ * spinBasis j = 1 := by
  ext k l
  have e : ((spinBasis j)ᴴ * spinBasis j) k l = star (spinVec j k) ⬝ᵥ spinVec j l := by
    simp [mul_apply, spinBasis, dotProduct]
  rw [e, one_apply]
  split_ifs with h
  · subst h; exact (spinVec_spec j k (by omega)).2.2.1
  · exact spinVec_orth j (by omega) (by omega) (fun hh => h (Fin.ext hh))

/-- The eigenbasis is complete. -/
lemma spinBasis_coisometry : spinBasis j * (spinBasis j)ᴴ = 1 := by
  have e : Fin (2 * j + 1) ≃ Site j := Fintype.equivOfCardEq (by simp; omega)
  exact (mul_eq_one_comm_of_equiv e).1 (spinBasis_isometry j)

/-- The eigenbasis is real. -/
lemma cj_spinBasis (b : Bool) : cj b (spinBasis j) = spinBasis j := by
  cases b
  · rfl
  · ext i k
    exact (spinVec_spec j k (by omega)).2.2.2.2 i

/-- A product with the eigenbasis, column by column. -/
lemma mul_spinBasis_apply (A : Matrix (Site j) (Site j) ℂ) (i : Site j) (k : Fin (2 * j + 1)) :
    (A * spinBasis j) i k = (A *ᵥ spinVec j k) i := rfl

/-- The first spin matrix in its eigenbasis. -/
lemma spinX_mul_spinBasis :
    spinX j * spinBasis j = spinBasis j * diagonal fun k : Fin (2 * j + 1) => (j : ℂ) - (k : ℕ) := by
  ext i k
  rw [mul_spinBasis_apply, (spinVec_spec j k (by omega)).1, mul_diagonal]
  simp [spinBasis, mul_comm]

/-- The reflection in the eigenbasis. -/
lemma siteMat_mul_spinBasis (r : ℤˣ) :
    siteMat j r * spinBasis j = spinBasis j * diagonal fun k : Fin (2 * j + 1) => sgn r ^ (k : ℕ) := by
  rcases Int.units_eq_one_or r with rfl | rfl
  · simp [siteMat_one]
  · ext i k
    rw [mul_spinBasis_apply, (spinVec_spec j k (by omega)).2.2.2.1, mul_diagonal]
    simp [spinBasis, mul_comm]

/-- Lowering in the eigenbasis. -/
lemma spinMinus_mul_spinBasis : spinMinus j * spinBasis j = spinBasis j * (stepUp j)ᴴ := by
  ext i k
  rw [mul_spinBasis_apply, mul_apply]
  by_cases hk : (k : ℕ) < 2 * j
  · have hs : (stepWeight j k : ℂ) ≠ 0 := by
      have := (Real.sqrt_pos.2 (show (0 : ℝ) < 2 * j by
        have : 0 < j := by omega
        positivity)).trans_le (sqrt_le_stepWeight j hk)
      exact_mod_cast this.ne'
    have hdef : spinVec j ((k : ℕ) + 1) =
        (stepWeight j k : ℂ)⁻¹ • spinMinus j *ᵥ spinVec j k := by
      simp [spinVec, stepWeight]
    rw [sum_eq_single ⟨(k : ℕ) + 1, by omega⟩]
    · simp [stepUp, spinBasis, hdef]
      field_simp
    · intro l _ hl
      have : ¬((l : ℕ) = k + 1) := fun h => hl (Fin.ext h)
      simp [stepUp, this]
    · simp
  · have hk' : (k : ℕ) = 2 * j := by omega
    have h0 : spinMinus j *ᵥ spinVec j k = 0 := by
      have e : star (spinMinus j *ᵥ spinVec j k) ⬝ᵥ (spinMinus j *ᵥ spinVec j k) = 0 := by
        rw [star_mulVec, spinMinus_conjTranspose, ← dotProduct_mulVec,
          (spinVec_spec j k (by omega)).2.1, dotProduct_smul, hk']
        simp
      refine funext fun i => norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)
      refine (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1
        (show ∑ a, ‖(spinMinus j *ᵥ spinVec j k) a‖ ^ 2 = 0 from ?_) i (mem_univ i)
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_sum, Complex.ofReal_zero, ← e]
      exact sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h0, sum_eq_zero fun l _ => ?_]
    · rfl
    · have : ¬((l : ℕ) = k + 1) := by omega
      simp [stepUp, this]

/-- Raising in the eigenbasis. -/
lemma spinPlus_mul_spinBasis : spinPlus j * spinBasis j = spinBasis j * stepUp j := by
  have h : (spinBasis j)ᴴ * (spinMinus j * spinBasis j) = (stepUp j)ᴴ := by
    rw [spinMinus_mul_spinBasis, ← Matrix.mul_assoc, spinBasis_isometry, Matrix.one_mul]
  have h' := congrArg conjTranspose h
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, spinMinus_conjTranspose] at h'
  rw [← h', ← Matrix.mul_assoc, ← Matrix.mul_assoc, spinBasis_coisometry,
    Matrix.one_mul]

end FreeFermion
