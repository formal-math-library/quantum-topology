/-
The principal image of triangular matrices and the minors of Pascal's matrix.
-/
import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Pascal's matrix

The principal homomorphism sends triangular matrices to triangular ones, with binomial
coefficients, and the exchange of the variables to the reversal of the basis.  The minors of
Pascal's matrix on consecutive rows are products of binomial coefficients and a Vandermonde
determinant, so they are positive where a triangular matrix allows it.

## Main statements

* `GarsideBaxter.HigherTeichmuller.principalHom_apply_of_upper`: triangular matrices.
* `GarsideBaxter.HigherTeichmuller.principalHom_swap`: the exchange of the variables.
* `GarsideBaxter.HigherTeichmuller.det_choose_pos`: the minors of Pascal's matrix.
-/

open scoped MatrixGroups
open Matrix MvPolynomial FockGoncharov

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The principal image of a matrix, column by column. -/
theorem principalHom_col (g : GL (Fin 2) R) (i j : Fin m) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) i j = coeff (formExponent i)
      ((C (g.val 0 0) * X 0 + C (g.val 1 0) * X 1) ^ (m - 1 - (j : ℕ)) *
        (C (g.val 0 1) * X 0 + C (g.val 1 1) * X 1) ^ (j : ℕ)) := by
  change coeff _ (linearSubst _ (MvPolynomial.monomial _ 1)) = _
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_one,
    one_mul, map_mul, map_pow, map_pow]
  simp [linearSubst, formExponent, Fin.sum_univ_two]

/-- The principal image of an upper triangular matrix. -/
theorem principalHom_apply_of_upper (g : GL (Fin 2) R) (hg : g.val 1 0 = 0) (i j : Fin m) :
    (principalHom m g : Matrix (Fin m) (Fin m) R) i j = ((j : ℕ).choose i : R) *
      (g.val 0 0 ^ (m - 1 - (j : ℕ)) * g.val 0 1 ^ ((j : ℕ) - i) * g.val 1 1 ^ (i : ℕ)) := by
  rw [principalHom_col, hg, map_zero, zero_mul, add_zero, add_comm (C (g.val 0 1) * X 0), add_pow,
    Finset.mul_sum, coeff_sum]
  have hterm : ∀ k : ℕ, (C (g.val 0 0) * X 0) ^ (m - 1 - (j : ℕ)) *
      ((C (g.val 1 1) * X 1) ^ k * (C (g.val 0 1) * X (0 : Fin 2)) ^ ((j : ℕ) - k) *
        ((j : ℕ).choose k : MvPolynomial (Fin 2) R)) =
      MvPolynomial.monomial (Finsupp.single 0 (m - 1 - (j : ℕ) + ((j : ℕ) - k)) +
        Finsupp.single 1 k) (((j : ℕ).choose k : R) * (g.val 0 0 ^ (m - 1 - (j : ℕ)) *
          g.val 0 1 ^ ((j : ℕ) - k) * g.val 1 1 ^ k)) := by
    intro k
    rw [← map_natCast (C (σ := Fin 2) (R := R)), mul_pow, mul_pow, mul_pow]
    simp only [← map_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul,
      mul_comm _ (C ((_ : ℕ) : R))]
    congr 1
    · rw [Finsupp.single_add]
      abel_nf
    · ring
  simp only [hterm, coeff_monomial]
  rw [Finset.sum_eq_single (i : ℕ)]
  · rcases le_or_gt (i : ℕ) j with h | h
    · rw [if_pos]
      ext a
      fin_cases a <;> simp [formExponent]
      omega
    · simp [Nat.choose_eq_zero_of_lt h]
  · intro k _ hk
    rw [if_neg]
    intro h
    simpa [formExponent, hk] using DFunLike.congr_fun h (1 : Fin 2)
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    simp [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i by omega)]

/-- The principal image of an upper triangular matrix is upper triangular. -/
theorem isUpperTriangular_principalHom (g : GL (Fin 2) R) (hg : g.val 1 0 = 0) :
    (principalHom m g : Matrix (Fin m) (Fin m) R).IsUpperTriangular := fun i j hij => by
  rw [principalHom_apply_of_upper g hg, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij),
    Nat.cast_zero, zero_mul]

/-- The exchange of the variables goes to the reversal of the basis. -/
theorem principalHom_swap {K : Type*} [Field K] (g : GL (Fin 2) K)
    (hg : g.val = !![0, 1; 1, 0]) : principalHom m g = revFrame := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [principalHom_col, hg]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, map_zero, map_one, zero_mul, one_mul, zero_add,
    add_zero, X_pow_eq_monomial, monomial_mul, coeff_monomial, mul_one]
  simp only [revFrame, Matrix.of_apply]
  refine if_congr ⟨fun h => Fin.ext ?_, fun h => ?_⟩ rfl rfl
  · have := DFunLike.congr_fun h (0 : Fin 2)
    simp [formExponent] at this
    simp only [Fin.val_rev]
    omega
  · subst h
    ext a
    fin_cases a <;> simp [formExponent] <;> omega

/-- The falling factorials at distinct points form a Vandermonde determinant. -/
theorem det_descFactorial_pos {k : ℕ} {d : Fin k → ℕ} (hd : StrictMono d) :
    0 < (Matrix.of fun a b : Fin k => ((d b).descFactorial a : ℝ)).det := by
  rw [← det_transpose]
  have h := det_eval_matrixOfPolynomials_eq_det_vandermonde (fun b => (d b : ℝ))
    (fun a : Fin k => descPochhammer ℝ a) (fun a => descPochhammer_natDegree (R := ℝ) (a : ℕ))
    (fun a => monic_descPochhammer ℝ a)
  have e : (Matrix.of fun a b : Fin k => ((d b).descFactorial a : ℝ))ᵀ =
      Matrix.of fun b a : Fin k => (descPochhammer ℝ a).eval (d b : ℝ) := by
    ext b a
    simp [descPochhammer_eval_eq_descFactorial]
  rw [e, ← h, det_vandermonde]
  exact Finset.prod_pos fun a _ => Finset.prod_pos fun b hb =>
    sub_pos.2 (Nat.cast_lt.2 (hd (Finset.mem_Ioi.1 hb)))

/-- **The minors of Pascal's matrix on consecutive rows are positive** where a triangular matrix
allows it. -/
theorem det_choose_pos {k : ℕ} (i : ℕ) {c : Fin k → ℕ} (hc : StrictMono c) (hi : ∀ b, i ≤ c b) :
    0 < (Matrix.of fun a b : Fin k => ((c b).choose (i + a) : ℝ)).det := by
  have e : (Matrix.of fun a b : Fin k => ((c b).choose (i + a) : ℝ)) =
      Matrix.diagonal (fun a : Fin k => (((i + a).choose i : ℝ) * ((a : ℕ).factorial : ℝ))⁻¹) *
        (Matrix.of fun a b : Fin k => ((c b - i).descFactorial a : ℝ)) *
          Matrix.diagonal fun b => ((c b).choose i : ℝ) := by
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have h1 : ((i + a).choose i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h2 : ((a : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : ((c b).choose (i + a) : ℝ) * ((i + a).choose i : ℝ) =
        ((c b).choose i : ℝ) * ((c b - i).choose a : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right i a),
        Nat.add_sub_cancel_left]
    field_simp
    linear_combination h3
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_pos (mul_pos (Finset.prod_pos fun a _ => inv_pos.2 (mul_pos ?_ ?_))
    (det_descFactorial_pos fun a b hab => ?_)) (Finset.prod_pos fun b _ => ?_)
  · exact Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_right _ _))
  · exact Nat.cast_pos.2 (Nat.factorial_pos _)
  · show c a - i < c b - i
    have := hc hab
    have := hi a
    omega
  · exact Nat.cast_pos.2 (Nat.choose_pos (hi b))

end GarsideBaxter.HigherTeichmuller
