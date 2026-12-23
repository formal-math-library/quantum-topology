/-
The points of the slice as polynomials of two by two matrices.
-/
import Canon.SymplecticKhovanov.Slice
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Polynomials of two by two matrices

The first block column `Y₀, …, Yₙ₋₁` of a matrix of the slice gives the monic polynomial
`xⁿ - Y₀ xⁿ⁻¹ - … - Yₙ₋₁` of `2 × 2` matrices.  Its determinant is the characteristic polynomial of
the matrix.

## Main definitions

* `FurtherProofs.SeidelSmith.tail`: the polynomial `Y₀ xⁿ⁻¹ + … + Yₙ₋₁`.
* `FurtherProofs.SeidelSmith.blockPolynomial`

## Main results

* `FurtherProofs.SeidelSmith.charpoly_sliceMatrix`
* `FurtherProofs.SeidelSmith.fderiv_adjointQuotient_apply`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- The polynomials of degree less than `n` with the entries of the blocks of a point of the slice
as coefficients. -/
def tail : Slice n →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ[X] where
  toFun y := Matrix.of fun a b => ∑ i : Fin n, monomial (n - 1 - i) (y.1 (i, a, b))
  map_add' y z := by
    ext1 a b
    simp [Finset.sum_add_distrib]
  map_smul' c y := by
    ext1 a b
    simp [Finset.smul_sum, smul_monomial]

/-- The monic polynomial of `2 × 2` matrices of a point of the slice. -/
def blockPolynomial (y : Slice n) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Matrix.scalar (Fin 2) (X ^ n) - tail y

/-- The coefficients of the lower terms. -/
theorem coeff_tail (y : Slice n) (a b : Fin 2) (i : Fin n) :
    (tail y a b).coeff (n - 1 - i) = y.1 (i, a, b) := by
  change (∑ j : Fin n, (monomial (n - 1 - j) (y.1 (j, a, b)) : ℂ[X])).coeff _ = _
  rw [finsetSum_coeff, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), coeff_monomial,
    if_pos rfl]
  rw [coeff_monomial, if_neg fun h => hj (Fin.ext (by omega))]

/-- The lower terms have degree less than `n`. -/
theorem degree_tail_lt (y : Slice n) (a b : Fin 2) : (tail y a b).degree < n := by
  change (∑ i : Fin n, (monomial (n - 1 - i) (y.1 (i, a, b)) : ℂ[X])).degree < n
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_)
  exact (degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 (by omega))

/-- Matrices of polynomials of degree less than `n` come from points of the slice. -/
theorem exists_tail_eq {T : Matrix (Fin 2) (Fin 2) ℂ[X]} (hT : ∀ a b, (T a b).degree < n)
    (h : (T 0 0).coeff (n - 1) + (T 1 1).coeff (n - 1) = 0) : ∃ y : Slice n, tail y = T := by
  refine ⟨⟨WithLp.toLp 2 fun p => (T p.2.1 p.2.2).coeff (n - 1 - p.1), fun i hi => ?_⟩, ?_⟩
  · simpa [hi] using h
  · ext a b k
    by_cases hk : k < n
    · have := coeff_tail (⟨WithLp.toLp 2 fun p => (T p.2.1 p.2.2).coeff (n - 1 - p.1),
        fun i hi => by simpa [hi] using h⟩ : Slice n) a b ⟨n - 1 - k, by omega⟩
      simp only [show n - 1 - (n - 1 - k) = k by omega] at this
      exact this
    · have hk' := Nat.cast_le (α := WithBot ℕ).2 (not_lt.1 hk)
      rw [coeff_eq_zero_of_degree_lt ((degree_tail_lt _ a b).trans_le hk'),
        coeff_eq_zero_of_degree_lt ((hT a b).trans_le hk')]

section Companion

variable {R : Type*} [CommRing R]

/-- Horner's scheme for the monic polynomial of `2 × 2` matrices with the coefficients `-Y i`. -/
private def horner (x : R) (Y : ℕ → Matrix (Fin 2) (Fin 2) R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | k + 1 => x • horner x Y k - Y k

/-- Horner's scheme as a sum. -/
private theorem horner_eq (x : R) (Y : ℕ → Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    horner x Y k = Matrix.scalar (Fin 2) (x ^ k) - ∑ i : Fin k, x ^ (k - 1 - i) • Y i := by
  induction k with
  | zero => simp [horner]
  | succ k ih =>
    have h : ∀ i : Fin k, x ^ (k + 1 - 1 - i.castSucc) • Y i.castSucc =
        x • (x ^ (k - 1 - i) • Y i) := fun i => by
      rw [smul_smul, ← pow_succ', Fin.val_castSucc]
      congr 2
      omega
    have h' : x • Matrix.scalar (Fin 2) (x ^ k) = Matrix.scalar (Fin 2) (x ^ (k + 1)) := by
      rw [Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.diagonal_smul, pow_succ']
      rfl
    rw [horner, ih, Fin.sum_univ_castSucc, smul_sub, Finset.smul_sum, sub_sub, h',
      Finset.sum_congr rfl fun i _ => h i]
    simp

/-- The determinant of a block triangular matrix. -/
theorem det_blockTriangular (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R)
    (hM : ∀ p q, p.1 < q.1 → M p q = 0) :
    M.det = ∏ k, (Matrix.of fun a b => M (k, a) (k, b)).det := by
  have h : M.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := fun p q hpq => hM p q hpq
  rw [h.det_fintype]
  refine Fintype.prod_equiv OrderDual.ofDual _ _ fun k => ?_
  let e : {p : Fin n × Fin 2 // (OrderDual.toDual ∘ Prod.fst) p = k} ≃ Fin 2 :=
    { toFun := fun p => p.1.2
      invFun := fun a => ⟨(OrderDual.ofDual k, a), rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext (congrArg OrderDual.ofDual p.2).symm rfl)
      right_inv := fun _ => rfl }
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  rfl

/-- The determinant of a companion matrix of `2 × 2` blocks. -/
theorem det_companion (x : R) (Y : ℕ → Matrix (Fin 2) (Fin 2) R)
    (M : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) R)
    (hM : ∀ p q, M p q = (if p = q then x else 0) - (if q.1 = 0 then Y p.1 p.2 q.2 else 0) -
      if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0) :
    M.det = (horner x Y (n + 1)).det := by
  let W : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) R := fun p q =>
    if q.1 = 0 then horner x Y p.1 p.2 q.2 else if p = q then 1 else 0
  have hW : W.det = 1 := by
    rw [det_blockTriangular W fun p q h => ?_]
    · refine Finset.prod_eq_one fun k _ => ?_
      have : (Matrix.of fun a b => W (k, a) (k, b)) = 1 := by
        ext a b
        by_cases hk : k = 0
        · subst hk
          simp [W, horner]
        · simp [W, hk, Matrix.one_apply]
      rw [this, Matrix.det_one]
    · have h0 : q.1 ≠ 0 := fun h0 => by simp [h0] at h
      simp [W, h0, show p ≠ q from fun h1 => by simp [h1] at h]
  have h1 : ∀ p q, q.1 ≠ 0 → (M * W) p q = M p q := fun p q hq => by
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · simp [W, hq]
    · exact fun r _ hr => by simp [W, hq, hr]
    · simp
  have h2 : ∀ p b, (M * W) p (0, b) = if p.1 = Fin.last n then horner x Y (n + 1) p.2 b else 0 :=
      fun p b => by
    have h3 : ∀ r, W r (0, b) = horner x Y r.1 r.2 b := fun r => if_pos rfl
    have h4 : ∑ r : Fin (n + 1) × Fin 2, (if r.1 = 0 then Y p.1 p.2 r.2 else 0) *
        horner x Y r.1 r.2 b = Y p.1 p.2 b := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single 0 (by simp +contextual) (by simp)]
      simp [horner, Matrix.one_apply]
    have h5 : ∑ r : Fin (n + 1) × Fin 2, (if p.1.val + 1 = r.1.val ∧ p.2 = r.2 then 1 else 0) *
        horner x Y r.1 r.2 b = if p.1 = Fin.last n then 0 else horner x Y (p.1 + 1) p.2 b := by
      split_ifs with hp
      · refine Finset.sum_eq_zero fun r _ => ?_
        rw [if_neg, zero_mul]
        exact fun h => by
          have := r.1.2
          simp only [hp, Fin.val_last] at h
          omega
      · have hp' : p.1.val + 1 < n + 1 := by
          have := p.1.2
          have : p.1.val ≠ n := fun h => hp (Fin.ext h)
          omega
        rw [Finset.sum_eq_single (⟨p.1.val + 1, hp'⟩, p.2)]
        · simp
        · exact fun r _ hr => by
            rw [if_neg fun h => hr (Prod.ext (Fin.ext h.1.symm) h.2.symm), zero_mul]
        · simp
    simp only [Matrix.mul_apply, h3, hM, sub_mul, Finset.sum_sub_distrib, h4, h5]
    rw [Finset.sum_eq_single p (fun r _ hr => by rw [if_neg (Ne.symm hr), zero_mul]) (by simp),
      if_pos rfl]
    have h6 : horner x Y (p.1 + 1) p.2 b = x * horner x Y p.1 p.2 b - Y p.1 p.2 b := rfl
    split_ifs with hp
    · rw [sub_zero, ← h6, hp, Fin.val_last]
    · rw [h6, sub_self]
  have h7 : ∀ q : Fin (n + 1), q ≠ Fin.last n → (finRotate (n + 1) q).val = q.val + 1 :=
    fun q hq => coe_finRotate_of_ne_last hq
  have h8 : ((M * W).submatrix id (Equiv.prodCongrLeft fun _ => finRotate (n + 1))).det =
      M.det := by
    rw [Matrix.det_permute', Matrix.det_mul, hW, mul_one, Equiv.Perm.sign_prodCongrLeft,
      Fin.prod_univ_two, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
  have h9 : ∀ p q : Fin (n + 1) × Fin 2, q.1 ≠ Fin.last n →
      ((M * W).submatrix id (Equiv.prodCongrLeft fun _ => finRotate (n + 1))) p q =
        (if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then x else 0) - if p = q then 1 else 0 :=
      fun p q hq => by
    have h0 : finRotate (n + 1) q.1 ≠ 0 := fun h => by simpa [h] using h7 q.1 hq
    have e : (Equiv.prodCongrLeft fun _ : Fin 2 => finRotate (n + 1)) q =
        (finRotate (n + 1) q.1, q.2) := rfl
    rw [Matrix.submatrix_apply, e, h1 _ _ h0, hM, id, if_neg h0, sub_zero]
    simp only [Prod.ext_iff, Fin.ext_iff, h7 q.1 hq, add_left_inj]
  have h10 : ∀ p b, ((M * W).submatrix id (Equiv.prodCongrLeft fun _ => finRotate (n + 1))) p
      (Fin.last n, b) = if p.1 = Fin.last n then horner x Y (n + 1) p.2 b else 0 := fun p b => by
    rw [← h2, Matrix.submatrix_apply, Equiv.prodCongrLeft_apply, finRotate_last, id]
  rw [← h8, det_blockTriangular _ fun p q h => ?_]
  · rw [Finset.prod_eq_single (Fin.last n) (fun k _ hk => ?_) (by simp)]
    · congr 1
      ext a b
      rw [Matrix.of_apply, h10, if_pos rfl]
    · have : (Matrix.of fun a b => ((M * W).submatrix id
          (Equiv.prodCongrLeft fun _ => finRotate (n + 1))) (k, a) (k, b)) = -1 := by
        ext a b
        rw [Matrix.of_apply, h9 _ _ hk]
        simp [Matrix.one_apply]
      rw [this, Matrix.det_neg, Matrix.det_one]
      simp
  · by_cases hq : q.1 = Fin.last n
    · obtain ⟨q, b⟩ := q
      obtain rfl : q = Fin.last n := hq
      rw [h10, if_neg h.ne]
    · have h' : p.1.val < q.1.val := h
      rw [h9 _ _ hq, if_neg (by omega), if_neg fun h1 => h.ne (congrArg Prod.fst h1), sub_zero]

end Companion

/-- **The characteristic polynomial** of a matrix of the slice. -/
theorem charpoly_sliceMatrix (y : Slice n) :
    (sliceMatrix y).charpoly = (blockPolynomial y).det := by
  rcases n with _ | n
  · have : blockPolynomial y = 1 := by
      ext1 a b
      simp [blockPolynomial, tail, Matrix.one_apply]
    simp [Matrix.charpoly, this]
  · have h := det_companion X (fun i => Matrix.of fun a b => C (if h : i < n + 1 then
      y.1 (⟨i, h⟩, a, b) else 0)) (charmatrix (sliceMatrix y)) fun p q => ?_
    · rw [Matrix.charpoly, h, horner_eq]
      congr 2
      ext1 a b
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_apply, Matrix.of_apply, dif_pos i.2, smul_eq_mul, mul_comm,
        C_mul_X_pow_eq_monomial]
    · rw [charmatrix_apply, sliceMatrix, Matrix.diagonal_apply]
      by_cases hq : q.1 = 0
      · have h : p.1.val + 1 ≠ q.1.val := by simp [hq]
        simp [hq, Nat.not_lt.2 p.1.is_le]
      · have h : q.1.val ≠ 0 := fun h => hq (Fin.ext h)
        rw [if_neg hq, if_neg h]
        split_ifs <;> simp

/-- The polarisation of the determinant of `2 × 2` matrices. -/
def mixedDet (P Q : Matrix (Fin 2) (Fin 2) ℂ[X]) : ℂ[X] :=
  P 0 0 * Q 1 1 + P 1 1 * Q 0 0 - P 0 1 * Q 1 0 - P 1 0 * Q 0 1

/-- The adjoint quotient as coefficients of the determinant. -/
theorem adjointQuotient_apply (y : Slice n) (k : Fin (2 * n - 1)) :
    adjointQuotient n y k = (blockPolynomial y).det.coeff k := by
  rw [← charpoly_sliceMatrix]
  rfl

/-- Linear functions of the determinant are smooth. -/
theorem contDiff_apply_det (φ : ℂ[X] →ₗ[ℂ] ℂ) :
    ContDiff ℂ ω fun y : Slice n => φ (blockPolynomial y).det := by
  have h : ∀ a b i, ContDiff ℂ ω fun y : Slice n => (blockPolynomial y a b).coeff i :=
      fun a b i => by
    let f : Slice n →ₗ[ℂ] ℂ := lcoeff ℂ i ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail
    exact contDiff_const.sub (LinearMap.toContinuousLinearMap f).contDiff
  have h1 : ∀ y : Slice n, φ (blockPolynomial y).det = ∑ k ∈ Finset.range (2 * n + 1),
      (blockPolynomial y).det.coeff k * φ (X ^ k) := fun y => by
    have h2 : (blockPolynomial y).det.natDegree < 2 * n + 1 := by
      rw [← charpoly_sliceMatrix, Matrix.charpoly_natDegree_eq_dim]
      simp [mul_comm]
    conv_lhs => rw [(blockPolynomial y).det.as_sum_range' _ h2, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [funext h1]
  simp only [Matrix.det_fin_two, coeff_sub, coeff_mul]
  exact ContDiff.sum fun k _ => ((ContDiff.sum fun i _ => (h _ _ _).mul (h _ _ _)).sub
    (ContDiff.sum fun i _ => (h _ _ _).mul (h _ _ _))).mul contDiff_const

/-- **The differential of the determinant.** -/
theorem fderiv_apply_det (φ : ℂ[X] →ₗ[ℂ] ℂ) (y v : Slice n) :
    fderiv ℂ (fun y => φ (blockPolynomial y).det) y v =
      -φ (mixedDet (blockPolynomial y) (tail v)) := by
  have h := ((contDiff_apply_det φ).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v
  refine h.unique ?_
  have h2 : ∀ t : ℂ, φ (blockPolynomial (y + t • v)).det = φ (blockPolynomial y).det +
      t * -φ (mixedDet (blockPolynomial y) (tail v)) + t ^ 2 * φ (tail v).det := fun t => by
    have h3 : (blockPolynomial (y + t • v)).det = (blockPolynomial y).det +
        t • -mixedDet (blockPolynomial y) (tail v) + t ^ 2 • (tail v).det := by
      have h4 : blockPolynomial (y + t • v) = blockPolynomial y - t • tail v := by
        rw [blockPolynomial, blockPolynomial, map_add, map_smul, sub_sub]
      simp only [h4, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_C_mul,
        mixedDet, C_pow]
      ring
    rw [h3, map_add, map_add, map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul]
  have h3 := (((hasDerivAt_id (0 : ℂ)).mul_const
    (-φ (mixedDet (blockPolynomial y) (tail v)))).const_add (φ (blockPolynomial y).det)).add
      (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const (φ (tail v).det))
  exact (h3.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall h2)

/-- The adjoint quotient is smooth. -/
theorem contDiff_adjointQuotient (n : ℕ) : ContDiff ℂ ω (adjointQuotient n) :=
  contDiff_pi.2 fun k => by
    simpa only [adjointQuotient_apply, lcoeff_apply] using contDiff_apply_det (lcoeff ℂ k)

/-- **The differential of the adjoint quotient.** -/
theorem fderiv_adjointQuotient_apply (y v : Slice n) (k : Fin (2 * n - 1)) :
    fderiv ℂ (adjointQuotient n) y v k = -(mixedDet (blockPolynomial y) (tail v)).coeff k := by
  have h := fderiv_apply_det (lcoeff ℂ k) y v
  simp only [lcoeff_apply, ← adjointQuotient_apply] at h
  rw [← h, fderiv_apply ((contDiff_adjointQuotient n).differentiable (by simp) y)]
  rfl

end FurtherProofs.SeidelSmith
