/-
Determinants of matrices of monomials with a dominant diagonal.
-/
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic

/-!
# Matrices of monomials with a dominant diagonal

A matrix of monomials in two variables whose diagonal entries have a total degree above those of
all other entries has a nonzero determinant: at a point `(t, t)` with `t` large it is strictly
diagonally dominant.

## Main results

* `Matrix.det_monomial_ne_zero_of_degree_lt`.
-/

namespace Matrix

/-- A matrix with the entries `X 0 ^ α x y * X 1 ^ β x y` whose diagonal entries have total degree
`d` and whose other entries have lower degree has nonzero determinant. -/
theorem det_monomial_ne_zero_of_degree_lt {D : Type*} [Fintype D] [DecidableEq D]
    (α β : D → D → ℕ) (d : ℕ) (hdiag : ∀ x, α x x + β x x = d)
    (hoff : ∀ x y, x ≠ y → α x y + β x y < d) :
    (Matrix.of fun x y => (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ α x y *
      MvPolynomial.X 1 ^ β x y).det ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Fintype.card D : ℝ) + 1 := ⟨_, rfl⟩
  have ht1 : (1 : ℝ) ≤ t := by rw [ht]; simp
  have h := congrArg (MvPolynomial.eval fun _ : Fin 2 => (t : ℂ)) h0
  rw [RingHom.map_det, map_zero] at h
  refine det_ne_zero_of_sum_row_lt_diag (K := ℂ) (fun x => ?_) h
  have hent : ∀ u v, ((MvPolynomial.eval fun _ : Fin 2 => (t : ℂ)).mapMatrix
      (Matrix.of fun x y => (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ α x y *
        MvPolynomial.X 1 ^ β x y)) u v = ((t ^ (α u v + β u v) : ℝ) : ℂ) := by
    intro u v
    simp [pow_add]
  have hnorm : ∀ k : ℕ, ‖((t ^ k : ℝ) : ℂ)‖ = t ^ k := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) k)]
  simp only [hent, hnorm, hdiag]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : Finset.univ.erase x = ∅ := Finset.eq_empty_of_forall_notMem fun y hy =>
      Nat.not_lt_zero _ (hoff x y (Finset.ne_of_mem_erase hy).symm)
    rw [hsub, Finset.sum_empty, pow_zero]
    exact one_pos
  · calc ∑ y ∈ Finset.univ.erase x, t ^ (α x y + β x y)
        ≤ ∑ _y ∈ Finset.univ.erase x, t ^ (d - 1) :=
          Finset.sum_le_sum fun y hy => pow_le_pow_right₀ ht1
            (Nat.le_sub_one_of_lt (hoff x y (Finset.ne_of_mem_erase hy).symm))
      _ = ((Finset.univ.erase x).card : ℝ) * t ^ (d - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < t * t ^ (d - 1) := by
          refine mul_lt_mul_of_pos_right ?_ (pow_pos (by linarith) _)
          have hle := Finset.card_erase_le (s := (Finset.univ : Finset D)) (a := x)
          rw [Finset.card_univ] at hle
          have : ((Finset.univ.erase x).card : ℝ) ≤ Fintype.card D := by exact_mod_cast hle
          linarith
      _ = t ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]

end Matrix
