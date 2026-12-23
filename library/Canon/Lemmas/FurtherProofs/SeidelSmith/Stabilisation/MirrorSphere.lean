/-
The real points of a fibre with a small pair form a bundle of spheres.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Conjugation.Mirror
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Core
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Pauli
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Symmetric
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Spheres

/-!
# The real points of a fibre with a small pair

The points of the fibre over the symmetric configuration and a pair `-η`, `η` that are their own
mirror images form the bundle of spheres over the same points of the smaller fibre.  They are the
products of the polynomials of these with `x - η N`, for the Hermitian matrices `N` of trace zero
and square one.

## Main results

* `SeidelSmith.mirror_eq_productSphere`
* `SeidelSmith.mirror_eq_productSphere_symmetricPoints`
-/

open Function Matrix Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov
open scoped ComplexConjugate

noncomputable section

namespace SeidelSmith

variable {n : ℕ}

/-- The mirror image of a polynomial of matrices, up to a sign. -/
private def reflected (P : Matrix (Fin 2) (Fin 2) ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Matrix.of fun a b => (-1) ^ (a.val + b.val) * ((P a.rev b.rev).map (starRingEnd ℂ)).comp (-X)

/-- The mirror image of a product. -/
private theorem reflected_mul (P Q : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    reflected (P * Q) = reflected P * reflected Q := by
  ext1 a b
  fin_cases a <;> fin_cases b <;>
    simp [reflected, Matrix.mul_apply, Fin.sum_univ_two, Fin.rev] <;> ring

/-- The polynomial of the mirror image of a point. -/
private theorem blockPolynomial_mirror_eq (y : Slice n) :
    blockPolynomial (mirror n y) = (-1 : ℂ[X]) ^ n • reflected (blockPolynomial y) := by
  ext1 a b
  rw [blockPolynomial_mirror, Matrix.smul_apply, smul_eq_mul, reflected, Matrix.of_apply, add_assoc,
    pow_add, mul_assoc]

/-- The mirror image of a linear factor. -/
private theorem reflected_linear {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.IsHermitian)
    (ht : N.trace = 0) (η : ℝ) : reflected ((X : ℂ[X]) • 1 - C.mapMatrix ((η : ℂ) • N)) =
      -((X : ℂ[X]) • 1 - C.mapMatrix ((η : ℂ) • N)) := by
  have h := fun a b => hN.apply a b
  simp only [Complex.star_def] at h
  rw [Matrix.trace_fin_two] at ht
  have h1 : (C (N 0 0) : ℂ[X]) + C (N 1 1) = 0 := by rw [← C_add, ht, C_0]
  ext1 a b
  fin_cases a <;> fin_cases b <;> simp [reflected, Fin.rev, h] <;>
    linear_combination -C (η : ℂ) * h1

/-- The determinant of a linear factor. -/
private theorem det_linear {N : Matrix (Fin 2) (Fin 2) ℂ} (ht : N.trace = 0) (h : N * N = 1)
    (η : ℂ) : ((X : ℂ[X]) • 1 - C.mapMatrix (η • N)).det = X ^ 2 - C (η ^ 2) := by
  have h1 : N.det = -1 := by
    have h2 := mul_self_fin_two N
    rw [h, ht, zero_smul, zero_sub] at h2
    have h3 := congrFun (congrFun h2 0) 0
    simp at h3
    linear_combination h3
  rw [sub_eq_add_neg, ← map_neg, det_smul_one_add, trace_mapMatrix_C, ← RingHom.map_det,
    Matrix.trace_neg, Matrix.trace_smul, ht, Matrix.det_neg, Matrix.det_smul, h1]
  simp [sub_eq_add_neg]

/-- The product of a linear factor with its conjugate. -/
private theorem linear_mul_linear {N : Matrix (Fin 2) (Fin 2) ℂ} (h : N * N = 1) (η : ℂ) :
    ((X : ℂ[X]) • 1 + C.mapMatrix (η • N)) * ((X : ℂ[X]) • 1 - C.mapMatrix (η • N)) =
      ((X : ℂ[X]) ^ 2 - C (η ^ 2)) • 1 := by
  have h1 : (C.mapMatrix (η • N) : Matrix (Fin 2) (Fin 2) ℂ[X]) * C.mapMatrix (η • N) =
      C (η ^ 2) • 1 := by
    rw [← map_mul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, ← sq]
    ext1 a b
    fin_cases a <;> fin_cases b <;> simp
  rw [add_mul, mul_sub, mul_sub, h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    one_mul, Matrix.mul_smul, mul_one, smul_smul, ← sq, sub_smul]
  abel

/-- A linear factor on the right can be cancelled. -/
private theorem mul_linear_cancel {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N * N = 1) {η : ℂ}
    {P Q : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (h : P * ((X : ℂ[X]) • 1 - C.mapMatrix (η • N)) = Q * ((X : ℂ[X]) • 1 - C.mapMatrix (η • N))) :
    P = Q := by
  have h1 := linear_mul_linear hN (-η)
  rw [neg_smul, map_neg, ← sub_eq_add_neg, sub_neg_eq_add, neg_sq] at h1
  have h2 := congrArg (· * ((X : ℂ[X]) • 1 + C.mapMatrix (η • N))) h
  simp only [Matrix.mul_assoc, h1, Matrix.mul_smul, mul_one] at h2
  exact smul_right_injective _ (X_pow_sub_C_ne_zero two_pos _) h2

/-- The linear model without its unipotent factor. -/
private theorem linearModel_eq (P : Matrix (Fin 2) (Fin 2) ℂ[X]) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    linearModel 0 0 0 0 P M = P * ((X : ℂ[X]) • 1 - C.mapMatrix M) := by
  rw [linearModel, zero_smul, map_zero, mul_zero, add_zero, C_0, sub_zero]

/-- The kernels at the two zeros of a polynomial that is its own mirror image are orthogonal. -/
private theorem exists_hermitian {m : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hP : P = (-1 : ℂ[X]) ^ m • reflected P) {η : ℝ} (h : P.det.eval (η : ℂ) = 0) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N.IsHermitian ∧ N.trace = 0 ∧ N * N = 1 ∧
      value η P * (1 + N) = 0 ∧ value (-η) P * (1 - N) = 0 := by
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff (M := value η P).2 (by rw [det_value, h])
  have h0 : v 0 * conj (v 0) + v 1 * conj (v 1) ≠ 0 := fun h0 => hv (by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h0
    have h1 := Complex.normSq_nonneg (v 0)
    have h2 := Complex.normSq_nonneg (v 1)
    exact funext (Fin.forall_fin_two.2 ⟨Complex.normSq_eq_zero.1 (by linarith),
      Complex.normSq_eq_zero.1 (by linarith)⟩))
  have h1 : ∀ a, (P a 0).eval (η : ℂ) * v 0 + (P a 1).eval (η : ℂ) * v 1 = 0 := fun a => by
    have h2 := congrFun hv' a
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, value] using h2
  have h2 : ∀ a b, (P a b).eval (-η : ℂ) =
      (-1) ^ m * ((-1) ^ (a.val + b.val) * conj ((P a.rev b.rev).eval (η : ℂ))) := fun a b => by
    conv_lhs => rw [hP]
    simp [reflected, eval_comp, eval_map]
    conv_lhs => rw [← Complex.conj_ofReal]
    exact eval₂_at_apply _ _
  refine ⟨(v 0 * conj (v 0) + v 1 * conj (v 1))⁻¹ • !![v 0 * conj (v 0) - v 1 * conj (v 1),
    2 * v 0 * conj (v 1); 2 * v 1 * conj (v 0), v 1 * conj (v 1) - v 0 * conj (v 0)],
    ?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  · simp [Matrix.trace_fin_two]
    ring
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring
  · ext a b
    fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, value] <;> field_simp
    · linear_combination 2 * conj (v 0) * h1 a
    · linear_combination 2 * conj (v 1) * h1 a
  · ext a b
    have h3 := congrArg conj (h1 a.rev)
    rw [map_add, map_mul, map_mul, map_zero] at h3
    fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, value, h2] <;> field_simp
    · linear_combination (-1) ^ m * (-1) ^ a.val * 2 * v 1 * h3
    · linear_combination -(-1) ^ m * (-1) ^ a.val * 2 * v 0 * h3

section Fibre

variable {c : Fin (2 * n) → ℂ} (hc : ∑ k, c k = 0) {c' : Fin (2 * (n + 1)) → ℂ} {η : ℝ}
  (hc' : ∏ k, (X - C (c' k)) = (X ^ 2 - C ((η : ℂ) ^ 2)) * ∏ k, (X - C (c k)))
include hc hc'

/-- The sum of the points with the pair. -/
private theorem sum_eq_zero_of_prod : ∑ k, c' k = 0 := by
  have h := congrArg nextCoeff hc'
  rw [prod_X_sub_C_nextCoeff, (monic_X_pow_sub_C _ two_ne_zero).nextCoeff_mul
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _), prod_X_sub_C_nextCoeff, hc,
    nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C]; exact two_pos),
    natDegree_X_pow_sub_C] at h
  rw [← neg_eq_zero, h]
  simp [coeff_X_pow, -map_pow]

/-- The points of the bundle of spheres as products. -/
private theorem linearChart_mem {Q : Slice n} (hQ : Q ∈ fibre n c)
    {N : Matrix (Fin 2) (Fin 2) ℂ} (ht : N.trace = 0) (hN : N * N = 1) :
    blockPolynomial (linearChart (place c) 0 0 0 (Q, (η : ℂ) • N)) =
        blockPolynomial Q * ((X : ℂ[X]) • 1 - C.mapMatrix ((η : ℂ) • N)) ∧
      linearChart (place c) 0 0 0 (Q, (η : ℂ) • N) ∈ fibre (n + 1) c' := by
  have h0 : place c = 0 := by rw [place, hc, neg_zero, zero_div]
  have h1 : shifted 0 Q = blockPolynomial Q := by
    ext1 a b
    simp [shifted]
  have h2 := linearModel_eq (blockPolynomial Q) ((η : ℂ) • N)
  have h3 := slicePoint_mem_fibre (n := n) (e := 0) (c := c')
    (isMonicOfDegree_linearModel (e := 0) (d := 0) (κ := 0) (t := 0) (N := (η : ℂ) • N)
      (isMonicOfDegree_blockPolynomial Q)) (by rw [sum_eq_zero_of_prod hc hc', mul_zero]) (by
        rw [h2, Matrix.det_mul, det_linear ht hN, (mem_fibre_iff hc Q).1 hQ, mul_comm, ← hc']
        simp)
  rw [h0, linearChart, h1, add_zero, ← h2]
  exact h3

end Fibre

/-- The points of a fibre with a real pair that are their own mirror images form the bundle of
spheres over those of the smaller fibre. -/
theorem mirror_eq_productSphere (hn : 1 ≤ n) {c : Fin (2 * n) → ℂ} (hc : ∑ k, c k = 0)
    {c' : Fin (2 * (n + 1)) → ℂ} {η : ℝ} (hη : η ≠ 0)
    (hc' : ∏ k, (X - C (c' k)) = (X ^ 2 - C ((η : ℂ) ^ 2)) * ∏ k, (X - C (c k))) :
    {y | y ∈ fibre (n + 1) c' ∧ mirror (n + 1) y = y} =
      productSphere c η {y | y ∈ fibre n c ∧ mirror n y = y} := by
  ext y
  constructor
  · rintro ⟨hy, hm⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨P, hPy⟩ : ∃ P, P = blockPolynomial y := ⟨_, rfl⟩
    have hP : P = (-1 : ℂ[X]) ^ (m + 1 + 1) • reflected P := by
      rw [hPy, ← blockPolynomial_mirror_eq, hm]
    have hdet : P.det = (X ^ 2 - C ((η : ℂ) ^ 2)) * ∏ k, (X - C (c k)) := by
      rw [hPy, (mem_fibre_iff (sum_eq_zero_of_prod hc hc') y).1 hy, hc']
    obtain ⟨N, hN, ht, hN1, h1, h2⟩ := exists_hermitian hP (η := η) (by simp [hdet])
    -- the product with the other linear factor vanishes at both points of the pair
    have h3 := isMonicOfDegree_linearModel (e := 0) (d := 0) (κ := 0) (t := 0)
      (N := -((η : ℂ) • N)) (hPy ▸ isMonicOfDegree_blockPolynomial y)
    rw [linearModel_eq, map_neg, sub_neg_eq_add] at h3
    have hv : ∀ d, value d ((X : ℂ[X]) • 1 + C.mapMatrix ((η : ℂ) • N)) = d • 1 + (η : ℂ) • N := by
      intro d
      ext a b
      fin_cases a <;> fin_cases b <;> simp [value]
    obtain ⟨F, hF, hPF⟩ := h3.exists_eq_mul (d := (η : ℂ)) fun a b => by
      change value (η : ℂ) (P * _) a b = 0
      rw [value_mul, hv, ← smul_add, Matrix.mul_smul, h1, smul_zero, Matrix.zero_apply]
    obtain ⟨R, hR, hFR⟩ := hF.exists_eq_mul (d := -(η : ℂ)) fun a b => by
      have h4 : value (-η : ℂ) (P * ((X : ℂ[X]) • 1 + C.mapMatrix ((η : ℂ) • N))) a b = 0 := by
        rw [value_mul, hv, show -(η : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (η : ℂ) • N =
          -(η : ℂ) • (1 - N) by module, Matrix.mul_smul, h2, smul_zero, Matrix.zero_apply]
      have h5 : ((P * ((X : ℂ[X]) • 1 + C.mapMatrix ((η : ℂ) • N))) a b).eval (-η : ℂ) = 0 := h4
      rw [hPF, eval_mul, mul_eq_zero] at h5
      refine h5.resolve_left ?_
      rw [eval_sub, eval_X, eval_C, show -(η : ℂ) - η = -2 * η by ring]
      simpa using hη
    have h4 : P = R * ((X : ℂ[X]) • 1 - C.mapMatrix ((η : ℂ) • N)) := by
      refine smul_right_injective _ (X_pow_sub_C_ne_zero (n := 2) two_pos ((η : ℂ) ^ 2)) ?_
      have h5 : P * ((X : ℂ[X]) • 1 + C.mapMatrix ((η : ℂ) • N)) =
          ((X : ℂ[X]) ^ 2 - C ((η : ℂ) ^ 2)) • R := by
        ext1 a b
        rw [hPF, hFR, Matrix.smul_apply, smul_eq_mul, C_neg, C_pow]
        ring
      have h6 := congrArg (· * ((X : ℂ[X]) • 1 - C.mapMatrix ((η : ℂ) • N))) h5
      simp only [Matrix.mul_assoc, linear_mul_linear hN1, Matrix.mul_smul, mul_one,
        Matrix.smul_mul] at h6
      exact h6
    have h5 : R.det = ∏ k, (X - C (c k)) := by
      rw [h4, Matrix.det_mul, det_linear ht hN1, mul_comm] at hdet
      exact mul_left_cancel₀ (X_pow_sub_C_ne_zero two_pos _) hdet
    obtain ⟨h6, h7⟩ := slicePoint_mem_fibre (e := 0) hR (c := c) (by rw [hc, mul_zero])
      (by simpa using h5)
    refine ⟨slicePoint m 0 R, ⟨h7, blockPolynomial_injective ?_⟩, N, hN, ht, hN1,
      blockPolynomial_injective ?_⟩
    · refine mul_linear_cancel hN1 (η := η) ?_
      rw [blockPolynomial_mirror_eq, h6, ← h4, hP]
      conv_rhs => rw [h4]
      rw [reflected_mul, reflected_linear hN ht, pow_succ _ (m + 1), mul_smul, neg_one_smul,
        mul_neg, neg_neg, Matrix.smul_mul]
    · rw [(linearChart_mem hc hc' h7 ht hN1).1, h6, ← h4, hPy]
  · rintro ⟨Q, ⟨hQ, hm⟩, N, hN, ht, hN1, rfl⟩
    obtain ⟨h1, h2⟩ := linearChart_mem hc hc' hQ ht hN1
    refine ⟨h2, blockPolynomial_injective ?_⟩
    have h3 := blockPolynomial_mirror_eq Q
    rw [hm] at h3
    rw [blockPolynomial_mirror_eq, h1, reflected_mul, reflected_linear hN ht, pow_succ, mul_smul,
      neg_one_smul, mul_neg, neg_neg, ← Matrix.smul_mul, ← h3]

/-- Products over a tuple with a pair inserted. -/
theorem prod_insertPair {α M : Type*} [CommMonoid M] (f : α → M) (z : Fin (2 * n) → α) (p q : α) :
    ∏ k, f (insertPair z p q k) = f p * f q * ∏ k, f (z k) := by
  let i : Fin (2 * n + 1 + 1) := ⟨n, by omega⟩
  let j : Fin (2 * n + 1) := ⟨n, by omega⟩
  have hj : (i.succAbove j).val = n + 1 := by simp [Fin.succAbove, i, j]
  have h : ∀ k : Fin (2 * n), insertPair z p q (i.succAbove (j.succAbove k)) = z k := fun k => by
    rcases lt_or_ge k.val n with hk | hk
    · have h1 : (i.succAbove (j.succAbove k)).val = k.val := by
        simp [Fin.succAbove, i, j, Fin.lt_def, hk]
      simp [insertPair, h1, hk]
    · have h1 : (i.succAbove (j.succAbove k)).val = k.val + 2 := by
        simp [Fin.succAbove, i, j, Fin.lt_def, hk.not_gt, (hk.trans (Nat.le_succ _)).not_gt]
      rw [insertPair, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      exact congrArg z (Fin.ext (by simp [h1]))
  refine (Fin.prod_univ_succAbove _ i).trans ?_
  rw [Fin.prod_univ_succAbove _ j, ← mul_assoc]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (Finset.prod_congr rfl fun k _ => congrArg f (h k))
  · simp [insertPair, i]
  · simp [insertPair, hj]

/-- **The real points of a fibre with a small pair**, for the symmetric configuration. -/
theorem mirror_eq_productSphere_symmetricPoints (hn : 1 ≤ n) {η : ℝ} (hη : η ≠ 0) :
    {y | y ∈ fibre (n + 1) (fun k => ((insertPair (symmetricPoints n) (-η) η k : ℝ) : ℂ)) ∧
        mirror (n + 1) y = y} =
      productSphere (fun k => (symmetricPoints n k : ℂ)) η
        {y | y ∈ fibre n (fun k => (symmetricPoints n k : ℂ)) ∧ mirror n y = y} := by
  refine mirror_eq_productSphere hn ?_ hη ?_
  · rw [← Complex.ofReal_sum, sum_eq_zero_of_symmetric symmetricPoints_rev, Complex.ofReal_zero]
  · rw [prod_insertPair fun x : ℝ => (X - C (x : ℂ) : ℂ[X]), Complex.ofReal_neg, C_neg, C_pow]
    ring

end SeidelSmith
