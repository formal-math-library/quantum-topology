import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Charts
import Mathlib.Algebra.CubicDiscriminant

/-!
# The fibres in the coordinates near a double locus

The two charts near a double locus give the points of the fibres over configurations with two or
three points near the double one, and both have a bijective derivative along the locus.

## Main results

* `FurtherProofs.SeidelSmith.linearChart_mem_fibre`
* `FurtherProofs.SeidelSmith.cubicChart_mem_fibre`
* `FurtherProofs.SeidelSmith.linearChart_eq_cubicChart`
* `FurtherProofs.SeidelSmith.bijective_fderiv_linearChart`
* `FurtherProofs.SeidelSmith.bijective_fderiv_cubicChart`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ} {e d κ t : ℂ} {P Q : Matrix (Fin 2) (Fin 2) ℂ[X]}
  {N m : Matrix (Fin 2) (Fin 2) ℂ}

/-- The polynomial of the point of a monic polynomial. -/
theorem blockPolynomial_slicePoint (hP : IsMonicOfDegree (n + 1) P) :
    blockPolynomial (slicePoint n e P) =
      P - (C (P.trace.coeff n / 2) * (X - C e) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) := by
  have hd : ((X - C e) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  ext a b k
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, coeff_sub, blockPolynomial,
    Matrix.sub_apply, coeff_sub, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rcases lt_or_ge k (n + 1) with hk | hk
  · have h := coeff_tail (slicePoint n e P) a b ⟨n - k, by omega⟩
    simp only [show n + 1 - 1 - (n - k) = k by omega] at h
    rw [h]
    change _ - ((if a = b then (P.trace.coeff n / 2) * ((X - C e) ^ n).coeff (n - (n - k)) else 0) -
      (P a b).coeff (n - (n - k))) = _
    rw [show n - (n - k) = k by omega]
    split_ifs
    · rw [mul_one, coeff_C_mul, coeff_X_pow, if_neg hk.ne]
      ring
    · simp
  · rw [coeff_eq_zero_of_degree_lt ((degree_tail_lt _ a b).trans_le (Nat.cast_le.2 hk))]
    have h1 : ((X - C e) ^ n).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rcases hk.eq_or_lt with rfl | hk
    · rw [hP.coeff_eq]
      split_ifs <;> simp [h1]
    · rw [coeff_eq_zero_of_natDegree_lt ((hP.natDegree_le a b).trans_lt hk)]
      split_ifs <;> simp [h1, coeff_X_pow, hk.ne']

/-- The second highest coefficient of the determinant is the trace. -/
theorem IsMonicOfDegree.coeff_det_pred (hP : IsMonicOfDegree (n + 1) P) :
    P.det.coeff (2 * n + 1) = P.trace.coeff n := by
  have h1 : ∀ a, (P a a).Monic := fun a =>
    monic_of_natDegree_le_of_coeff_eq_one _ (hP.natDegree_le a a) (by rw [hP.coeff_eq, if_pos rfl])
  have h2 : ∀ a, (P a a).natDegree = n + 1 := fun a =>
    natDegree_eq_of_le_of_coeff_ne_zero (hP.natDegree_le a a) (by rw [hP.coeff_eq]; simp)
  have h3 : ∀ a b, a ≠ b → (P a b).natDegree ≤ n := fun a b hab =>
    natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
      rcases (show n + 1 ≤ k from hk).eq_or_lt with rfl | hk
      · rw [hP.coeff_eq, if_neg hab]
      · exact coeff_eq_zero_of_natDegree_lt ((hP.natDegree_le a b).trans_lt hk)
  have h4 := (h1 0).nextCoeff_mul (h1 1)
  have h5 : (P 0 0 * P 1 1).natDegree = 2 * n + 1 + 1 := by
    rw [(h1 0).natDegree_mul (h1 1), h2, h2]
    ring
  have h6 : (P 0 1 * P 1 0).coeff (2 * n + 1) = 0 := coeff_eq_zero_of_natDegree_lt
    ((natDegree_mul_le.trans
      (add_le_add (h3 0 1 (by simp)) (h3 1 0 (by simp)))).trans_lt (by omega))
  rw [nextCoeff_of_natDegree_pos (by omega), nextCoeff_of_natDegree_pos (by rw [h2]; omega),
    nextCoeff_of_natDegree_pos (by rw [h2]; omega), h5, h2, h2, Nat.add_sub_cancel,
    Nat.add_sub_cancel] at h4
  rw [Matrix.det_fin_two, coeff_sub, h6, sub_zero, h4, Matrix.trace_fin_two, coeff_add]

/-- **Points of a fibre** from polynomials. -/
theorem slicePoint_mem_fibre (hP : IsMonicOfDegree (n + 1) P) {c : Fin (2 * (n + 1)) → ℂ}
    (hc : ∑ k, c k = -(2 * n + 2) * e) (hdet : P.det = ∏ k, (X - C (c k + e))) :
    blockPolynomial (slicePoint n e P) = P ∧ slicePoint n e P ∈ fibre (n + 1) c := by
  have h1 : P.trace.coeff n = 0 := by
    have h := coeff_prod_X_sub_C (n := n + 1) (by omega) (μ := fun k => c k + e) (by
      rw [Finset.sum_add_distrib, hc]
      simp
      ring)
    rwa [← hdet, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, hP.coeff_det_pred] at h
  have h2 : blockPolynomial (slicePoint n e P) = P := by
    rw [blockPolynomial_slicePoint hP, h1]
    simp
  refine ⟨h2, ?_⟩
  rw [fibre, Set.mem_ofPred_eq, charpoly_sliceMatrix, h2, hdet]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h3 : (2 * ((n + 1 : ℕ) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
  rw [hc, show -(2 * (n : ℂ) + 2) * e / (2 * ((n + 1 : ℕ) : ℂ)) = -e by
    field_simp
    push_cast
    ring, sub_neg_eq_add]

/-- Products of monic polynomials of matrices. -/
theorem IsMonicOfDegree.mul {k l : ℕ} (hP : IsMonicOfDegree k P) (hQ : IsMonicOfDegree l Q) :
    IsMonicOfDegree (k + l) (P * Q) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans (add_le_add (hP.natDegree_le a 0) (hQ.natDegree_le 0 b)))
      (natDegree_mul_le.trans (add_le_add (hP.natDegree_le a 1) (hQ.natDegree_le 1 b)))
  · rw [Matrix.mul_apply, Fin.sum_univ_two, coeff_add,
      coeff_mul_add_eq_of_natDegree_le (hP.natDegree_le a 0) (hQ.natDegree_le 0 b),
      coeff_mul_add_eq_of_natDegree_le (hP.natDegree_le a 1) (hQ.natDegree_le 1 b), hP.coeff_eq,
      hP.coeff_eq, hQ.coeff_eq, hQ.coeff_eq]
    fin_cases a <;> fin_cases b <;> simp

/-- Terms of lower degree do not matter. -/
theorem IsMonicOfDegree.add {k : ℕ} (hP : IsMonicOfDegree k P)
    (hQ : ∀ a b, (Q a b).degree < (k : WithBot ℕ)) : IsMonicOfDegree k (P + Q) :=
  ⟨fun a b => natDegree_add_le_of_degree_le (hP.natDegree_le a b)
    (natDegree_le_of_degree_le (hQ a b).le), fun a b => by
      rw [Matrix.add_apply, coeff_add, hP.coeff_eq, coeff_eq_zero_of_degree_lt (hQ a b), add_zero]⟩

/-- A constant polynomial on the right does not change the bound of the degree. -/
theorem degree_mul_mapMatrix_C_lt {k : ℕ} (hQ : ∀ a b, (Q a b).degree < (k : WithBot ℕ))
    (a b : Fin 2) : ((Q * C.mapMatrix N) a b).degree < (k : WithBot ℕ) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (degree_mul_le _ _).trans_lt ((add_le_of_nonpos_right degree_C_le).trans_lt (hQ a 0))
  · exact (degree_mul_le _ _).trans_lt ((add_le_of_nonpos_right degree_C_le).trans_lt (hQ a 1))

/-- A translation does not change the highest coefficient. -/
theorem coeff_taylor_of_natDegree_le {p : ℂ[X]} {k : ℕ} (h : p.natDegree ≤ k) :
    (taylor e p).coeff k = p.coeff k := by
  rcases h.eq_or_lt with rfl | h
  · exact coeff_taylor_natDegree e p
  · rw [coeff_eq_zero_of_natDegree_lt h,
      coeff_eq_zero_of_natDegree_lt ((natDegree_taylor _ _).trans_lt h)]

theorem isMonicOfDegree_shifted (Q : Slice n) : IsMonicOfDegree n (shifted e Q) :=
  ⟨fun a b => (natDegree_taylor _ _).trans_le (natDegree_blockPolynomial_le Q a b), fun a b =>
    (coeff_taylor_of_natDegree_le (natDegree_blockPolynomial_le Q a b)).trans
      (coeff_blockPolynomial Q a b)⟩

theorem IsMonicOfDegree.degree_reduced_lt (hQ : IsMonicOfDegree n Q) (a b : Fin 2) :
    (reduced κ d Q a b).degree < (n : WithBot ℕ) := by
  refine degree_mul_mapMatrix_C_lt (fun a b => ?_) a b
  rw [Matrix.map_apply]
  rcases eq_or_ne (Q a b) 0 with h | h
  · rw [h, zero_divByMonic, degree_zero]
    exact WithBot.bot_lt_coe n
  · exact (degree_divByMonic_lt _ _ h (by rw [degree_X_sub_C]; exact one_pos)).trans_le
      (natDegree_le_iff_degree_le.1 (hQ.natDegree_le a b))

/-- Multiplication with `x - e`. -/
theorem IsMonicOfDegree.smul {k : ℕ} (hQ : IsMonicOfDegree k Q) :
    IsMonicOfDegree (k + 1) ((X - C e) • Q) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact natDegree_mul_le.trans (add_le_add (hQ.natDegree_le a b) (natDegree_X_sub_C e).le)
  · rw [Matrix.smul_apply, smul_eq_mul, mul_comm,
      coeff_mul_add_eq_of_natDegree_le (hQ.natDegree_le a b) (natDegree_X_sub_C e).le, hQ.coeff_eq]
    simp

theorem isMonicOfDegree_linearModel (hQ : IsMonicOfDegree n Q) :
    IsMonicOfDegree (n + 1) (linearModel e d κ t Q N) := by
  refine (hQ.add (degree_mul_mapMatrix_C_lt hQ.degree_reduced_lt)).mul ?_
  have h : IsMonicOfDegree 0 (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩ <;> rw [Matrix.one_apply] <;> split_ifs <;> simp
  rw [sub_eq_add_neg, ← map_neg]
  exact h.smul.add fun a b => degree_C_le.trans_lt (by simp)

theorem isMonicOfDegree_cubicModel (hQ : IsMonicOfDegree n Q) :
    IsMonicOfDegree (n + 1) (cubicModel e d κ Q m) := by
  have hr := hQ.degree_reduced_lt (κ := κ) (d := d)
  rw [cubicModel, add_sub_assoc]
  refine hQ.smul.add fun a b => (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · refine degree_mul_mapMatrix_C_lt (fun a b => (degree_add_le _ _).trans_lt (max_lt ?_ ?_)) a b
    · refine degree_mul_mapMatrix_C_lt (fun a b => ?_) a b
      exact (natDegree_le_iff_degree_le.1 (hQ.natDegree_le a b)).trans_lt (by norm_cast; omega)
    · exact (hr a b).trans (by norm_cast; omega)
  · rw [Matrix.smul_apply, smul_eq_mul]
    refine (degree_lt_iff_coeff_zero _ _).2 fun k hk => coeff_eq_zero_of_natDegree_lt ?_
    rcases eq_or_ne (reduced κ d Q a b) 0 with h | h
    · rw [h, mul_zero, natDegree_zero]
      omega
    · have h1 := (natDegree_lt_iff_degree_lt h).2 (hr a b)
      have h2 := (natDegree_mul_C_le (X - C d) ((1 - kernelProjection κ d Q) * m).trace).trans_eq
        (natDegree_X_sub_C d)
      exact natDegree_mul_le.trans_lt (by omega)

section Fibre

variable {c : Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {Q : Slice n}

/-- The roots beside the double one. -/
theorem det_shifted (hn : 1 ≤ n) (hQ : Q ∈ fibre n c) :
    (shifted (place c) Q).det = ∏ k, (X - C (c k + place c)) := by
  have h : (shifted (place c) Q).det = taylorAlgHom (place c / n) (blockPolynomial Q).det :=
    ((taylorAlgHom (place c / n)).map_det (blockPolynomial Q)).symm
  rw [h, ← charpoly_sliceMatrix, show (sliceMatrix Q).charpoly = _ from hQ, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  change taylor _ _ = _
  rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← C_sub, sub_eq_add_neg X, ← C_neg]
  congr 2
  rw [place]
  have h1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (2 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  field_simp
  ring

/-- The derivative of the determinant at one of the roots. -/
theorem rootWeight_mul_eval (hc : Function.Injective c) :
    rootWeight c k₀ * (∏ k ∈ Finset.univ.erase k₀, (X - C (c k + place c))).eval (c k₀ + place c) =
      1 := by
  rw [eval_prod, rootWeight]
  simp only [eval_sub, eval_X, eval_C, add_sub_add_right_eq_sub]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun k hk =>
    sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hk).symm))

/-- The determinant with one root split off. -/
theorem det_shifted_eq_mul (hn : 1 ≤ n) (hQ : Q ∈ fibre n c) (k₀ : Fin (2 * n)) :
    (shifted (place c) Q).det = (X - C (c k₀ + place c)) *
      ∏ k ∈ Finset.univ.erase k₀, (X - C (c k + place c)) := by
  rw [det_shifted hn hQ]
  exact (Finset.mul_prod_erase _ (fun k => X - C (c k + place c)) (Finset.mem_univ k₀)).symm

/-- The sum of the roots. -/
theorem sum_eq_of_place : ∑ k, c k = -(2 * n + 2) * place c := by
  have h : (2 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
  rw [place]
  field_simp

variable {c' : Fin (2 * (n + 1)) → ℂ} {η : ℂ}

/-- **The fibres in the linear chart**: two roots `± η` beside those of `Q`. -/
theorem linearChart_mem_fibre (hn : 1 ≤ n) (hc : Function.Injective c) (hQ : Q ∈ fibre n c)
    (hN : N.trace = 0) (hη : N.det = -η ^ 2)
    (hc' : ∏ k, (X - C (c' k)) = (X ^ 2 - C (η ^ 2)) * ∏ k, (X - C (c k))) :
    blockPolynomial (linearChart (place c) (c k₀) (rootWeight c k₀) t (Q, N)) =
        linearModel (place c) (c k₀ + place c) (rootWeight c k₀) t (shifted (place c) Q) N ∧
      linearChart (place c) (c k₀) (rootWeight c k₀) t (Q, N) ∈ fibre (n + 1) c' := by
  generalize η ^ 2 = z at hη hc'
  refine slicePoint_mem_fibre (isMonicOfDegree_linearModel (isMonicOfDegree_shifted Q)) ?_ ?_
  · have h := congrArg nextCoeff hc'
    rw [prod_X_sub_C_nextCoeff, (monic_X_pow_sub_C _ two_ne_zero).nextCoeff_mul
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _), prod_X_sub_C_nextCoeff,
      nextCoeff_of_natDegree_pos (by rw [natDegree_X_pow_sub_C]; exact two_pos),
      natDegree_X_pow_sub_C] at h
    rw [← sum_eq_of_place, ← neg_inj, h]
    simp [coeff_X_pow]
  · rw [det_linearModel (det_shifted_eq_mul hn hQ k₀) (rootWeight_mul_eval hc) hN,
      det_shifted hn hQ, hη]
    have h := congrArg (taylorAlgHom (-place c)) hc'
    rw [map_prod, map_mul, map_prod] at h
    have h1 : ∀ z : ℂ, taylorAlgHom (-place c) (X - C z) = X - C (z + place c) := fun z => by
      change taylor _ _ = _
      rw [map_sub, taylor_X, taylor_C, C_neg, C_add]
      ring
    simp only [h1] at h
    rw [h, mul_comm]
    congr 1
    change _ = taylor _ _
    rw [map_sub, taylor_X_pow, taylor_C, C_neg, C_neg]
    ring

/-- **The fibres in the cubic chart**: three roots beside those of `Q` other than `c k₀`. -/
theorem cubicChart_mem_fibre (hn : 1 ≤ n) (hc : Function.Injective c) (hQ : Q ∈ fibre n c)
    {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P = kernelProjection (rootWeight c k₀) (c k₀ + place c) (shifted (place c) Q))
    (hc' : ∏ k, (X - C (c' k)) =
      ((X - C (c k₀)) * (X ^ 2 - C (((1 - P) * m).trace ^ 2)) + C (P * m).trace * X + C m.det) *
        ∏ k ∈ Finset.univ.erase k₀, (X - C (c k))) :
    blockPolynomial (cubicChart (place c) (c k₀) (rootWeight c k₀) (Q, m)) =
        cubicModel (place c) (c k₀ + place c) (rootWeight c k₀) (shifted (place c) Q) m ∧
      cubicChart (place c) (c k₀) (rootWeight c k₀) (Q, m) ∈ fibre (n + 1) c' := by
  have hdet := det_cubicModel (e := place c) (m := m) (det_shifted_eq_mul hn hQ k₀)
    (rootWeight_mul_eval hc)
  rw [← hP] at hdet
  generalize ((1 - P) * m).trace = a at hc' hdet
  generalize (P * m).trace = b at hc' hdet
  generalize m.det = δ at hc' hdet
  refine slicePoint_mem_fibre (isMonicOfDegree_cubicModel (isMonicOfDegree_shifted Q)) ?_ ?_
  · let p : Cubic ℂ := ⟨1, -c k₀, b - a ^ 2, c k₀ * a ^ 2 + δ⟩
    have hp : (X - C (c k₀)) * (X ^ 2 - C (a ^ 2)) + C b * X + C δ = p.toPoly := by
      simp only [Cubic.toPoly, p, C_1, C_neg, C_sub, C_add, C_mul, C_pow]
      ring
    have h := congrArg nextCoeff hc'
    rw [hp, prod_X_sub_C_nextCoeff, (Cubic.monic_of_a_eq_one rfl).nextCoeff_mul
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _), prod_X_sub_C_nextCoeff,
      nextCoeff_of_natDegree_pos (by
        rw [Cubic.natDegree_of_a_ne_zero (one_ne_zero : p.a ≠ 0)]
        exact three_pos),
      Cubic.natDegree_of_a_ne_zero (one_ne_zero : p.a ≠ 0), Cubic.coeff_eq_b] at h
    rw [← sum_eq_of_place, ← neg_inj, h, ← Finset.add_sum_erase _ c (Finset.mem_univ k₀), neg_add]
  · have h := congrArg (taylorAlgHom (-place c)) hc'
    rw [map_prod, map_mul, map_prod] at h
    have h1 : ∀ z : ℂ, taylorAlgHom (-place c) (X - C z) = X - C (z + place c) := fun z => by
      change taylor _ _ = _
      rw [map_sub, taylor_X, taylor_C, C_neg, C_add]
      ring
    simp only [h1] at h
    rw [h, hdet, mul_comm]
    congr 1
    change _ = taylor _ _
    simp only [LinearMap.map_add, LinearMap.map_sub, taylor_mul, taylor_X, taylor_C, C_neg, C_add,
      C_pow, taylor_pow]
    ring

/-- **The two charts agree** where both are defined. -/
theorem linearChart_eq_cubicChart (hn : 1 ≤ n) (hc : Function.Injective c) (hQ : Q ∈ fibre n c)
    (hN : N.trace = 0) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P = kernelProjection (rootWeight c k₀) (c k₀ + place c) (shifted (place c) Q)) :
    linearChart (place c) (c k₀) (rootWeight c k₀) 1 (Q, N) =
      cubicChart (place c) (c k₀) (rootWeight c k₀)
        (Q, (1 - P + P * N * (1 - P)) * (c k₀ • 1 - N) - c k₀ • (1 - P)) := by
  rw [linearChart, cubicChart, linearModel_eq_cubicModel (det_shifted_eq_mul hn hQ k₀)
    (rootWeight_mul_eval hc) hN, ← hP, add_sub_cancel_right]

end Fibre

/-- The value at `e` is not changed. -/
theorem value_blockPolynomial_slicePoint (hn : 1 ≤ n) (hP : IsMonicOfDegree (n + 1) P) :
    value e (blockPolynomial (slicePoint n e P)) = value e P := by
  rw [blockPolynomial_slicePoint hP, value, value, map_sub, sub_eq_self]
  ext1 a b
  simp [show n ≠ 0 by omega]

/-- The polynomial of a point changes linearly. -/
theorem shifted_add_smul (Q Q' : Slice n) (s : ℂ) (a b : Fin 2) : shifted e (Q + s • Q') a b =
    shifted e Q a b - C s * taylor (e / n) (tail Q' a b) := by
  change taylor _ (_ - tail (Q + s • Q') a b) = taylor _ (_ - tail Q a b) - _
  rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_C_mul]
  simp only [map_sub, map_add, taylor_mul, taylor_C]
  ring

/-- **The points of the double locus.** -/
theorem blockPolynomial_slicePoint_smul (hn : 1 ≤ n) (Q : Slice n) :
    blockPolynomial (slicePoint n e ((X - C e) • shifted e Q)) = (X - C e) • shifted e Q := by
  have hQ := isMonicOfDegree_shifted (e := e) Q
  have h : ((X - C e) • shifted e Q).trace.coeff n = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : ∀ p : ℂ[X], ((X - C e) * p).coeff (k + 1) = p.coeff k - e * p.coeff (k + 1) :=
      fun p => by rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    have h2 : ∀ a, (shifted e Q a a).coeff k = e - Q.1 (0, a, a) := fun a => by
      have h3 : (taylor (e / (k + 1 : ℕ)) (tail Q a a)).coeff k = Q.1 (0, a, a) := by
        rw [← coeff_tail Q a a 0]
        exact coeff_taylor_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
          (degree_lt_iff_coeff_zero _ _).1 (degree_tail_lt Q a a) j hj)
      change (taylor _ (_ - tail Q a a)).coeff k = _
      rw [map_sub, coeff_sub, h3, Matrix.scalar_apply, Matrix.diagonal_apply_eq, taylor_X_pow,
        coeff_X_add_C_pow, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 k.succ_ne_zero)]
    have h4 := Q.2 0 rfl
    rw [Matrix.trace_fin_two, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      coeff_add, h1, h1, h2, h2, hQ.coeff_eq, hQ.coeff_eq, if_pos rfl, if_pos rfl]
    linear_combination -h4
  rw [blockPolynomial_slicePoint hQ.smul, h]
  simp

/-- The derivative of a chart near a double locus is injective. -/
theorem injective_fderiv_of_value (hn : 1 ≤ n)
    {F : Slice n × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hF : ∀ z, IsMonicOfDegree (n + 1) (F z)) (h0 : ∀ Q, F (Q, 0) = (X - C e) • shifted e Q)
    {Q : Slice n} (hd : DifferentiableAt ℂ (fun z => slicePoint n e (F z)) (Q, 0))
    (hK : ∀ Q' m', ∃ K : Fin 2 → Fin 2 → ℂ → ℂ, (∀ a b, Differentiable ℂ (K a b)) ∧
      (∀ s a b, value e (F (Q + s • Q', s • m')) a b = s * K a b s) ∧
        ((∀ a b, K a b 0 = 0) → m' = 0)) :
    Function.Injective (fderiv ℂ (fun z => slicePoint n e (F z)) (Q, 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨Q', m'⟩ := v
  have h1 : HasDerivAt (fun s : ℂ => slicePoint n e (F (Q + s • Q', s • m'))) 0 0 := by
    have h := hd.hasFDerivAt.hasLineDerivAt (Q', m')
    rw [HasLineDerivAt] at h
    simp only [Prod.smul_mk, Prod.mk_add_mk, zero_add] at h
    exact h.congr_deriv hv
  -- linear functions of the polynomial have derivative zero
  have h2 : ∀ (φ : ℂ[X] →ₗ[ℂ] ℂ) (a b : Fin 2), HasDerivAt (fun s : ℂ =>
      φ (blockPolynomial (slicePoint n e (F (Q + s • Q', s • m'))) a b)) 0 0 := fun φ a b => by
    let ψ : Slice (n + 1) →ₗ[ℂ] ℂ := φ ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail
    have h3 := ((LinearMap.toContinuousLinearMap ψ).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      h1).const_sub (φ (Matrix.scalar (Fin 2) (X ^ (n + 1)) a b))
    rw [map_zero, neg_zero] at h3
    rw [show (fun s : ℂ => φ (blockPolynomial (slicePoint n e (F (Q + s • Q', s • m'))) a b)) =
      fun s => _ from funext fun s => map_sub φ _ _]
    exact h3
  obtain ⟨K, hK1, hK2, hK3⟩ := hK Q' m'
  obtain rfl : m' = 0 := hK3 fun a b => by
    have h3 : (fun s : ℂ => leval e (blockPolynomial
        (slicePoint n e (F (Q + s • Q', s • m'))) a b)) = fun s => s * K a b s := funext fun s => by
      rw [← hK2, ← value_blockPolynomial_slicePoint hn (hF _)]
      rfl
    have h4 := h2 (leval e) a b
    rw [h3] at h4
    simpa using (h4.unique ((hasDerivAt_id' (0 : ℂ)).fun_mul (hK1 a b 0).hasDerivAt)).symm
  have hQ' : ∀ a b, tail Q' a b = 0 := fun a b => by
    have h3 : (X - C e) * taylor (e / n) (tail Q' a b) = 0 := by
      ext k
      have h4 : (fun s : ℂ => lcoeff ℂ k (blockPolynomial
          (slicePoint n e (F (Q + s • Q', s • 0))) a b)) = fun s =>
            ((X - C e) * shifted e Q a b).coeff k -
              s * ((X - C e) * taylor (e / n) (tail Q' a b)).coeff k := funext fun s => by
        rw [smul_zero, h0, blockPolynomial_slicePoint_smul hn, Matrix.smul_apply, shifted_add_smul,
          smul_eq_mul, mul_sub, lcoeff_apply, coeff_sub, mul_left_comm, coeff_C_mul]
      have h5 := h2 (lcoeff ℂ k) a b
      rw [h4] at h5
      simpa using (h5.unique (((hasDerivAt_id' (0 : ℂ)).mul_const _).const_sub _)).symm
    exact (taylor_eq_zero _ _).1 ((mul_eq_zero.1 h3).resolve_left (X_sub_C_ne_zero e))
  refine Prod.ext (Subtype.ext (PiLp.ext fun p => ?_)) rfl
  rw [← coeff_tail Q' p.2.1 p.2.2 p.1, hQ']
  rfl

theorem linearModel_zero : linearModel e d κ t Q 0 = (X - C e) • Q := by
  rw [linearModel, Matrix.zero_mul, smul_zero, map_zero, mul_zero, add_zero, sub_zero,
    Matrix.mul_smul, mul_one]

theorem cubicModel_zero : cubicModel e d κ Q 0 = (X - C e) • Q := by
  rw [cubicModel, map_zero, mul_zero, mul_zero, Matrix.trace_zero, C_0, mul_zero, zero_smul,
    add_zero, sub_zero]

variable {c : Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {Q : Slice n}

/-- The charts agree on the double locus. -/
theorem cubicChart_zero (Q : Slice n) :
    cubicChart e d κ (Q, 0) = linearChart e d κ t (Q, 0) := by
  rw [cubicChart, linearChart, cubicModel_zero, linearModel_zero]

/-- The points of the double locus in the charts. -/
theorem blockPolynomial_linearChart_zero (hn : 1 ≤ n) (Q : Slice n) :
    blockPolynomial (linearChart e d κ t (Q, 0)) = (X - C e) • shifted e Q := by
  rw [linearChart, linearModel_zero, blockPolynomial_slicePoint_smul hn]

/-- Injective derivatives are bijective, by the dimensions. -/
theorem bijective_of_injective (hn : 1 ≤ n)
    {L : Slice n × Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Slice (n + 1)} (hL : Function.Injective L) :
    Function.Bijective L := by
  refine ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1
    hL⟩
  rw [Module.finrank_prod, finrank_slice, finrank_slice, Module.finrank_matrix]
  simp
  omega

theorem bijective_fderiv_linearChart (hn : 1 ≤ n) (hQ : Q ∈ fibre n c) (h0 : ∀ k, c k ≠ 0) :
    Function.Bijective (fderiv ℂ (linearChart (place c) d κ t) (Q, 0)) := by
  have hs : Differentiable ℂ (linearChart (n := n) (place c) d κ t) :=
    (contDiff_linearChart.comp (contDiff_prodMk_right (place c, d, κ, t))).differentiable (by simp)
  refine bijective_of_injective hn (injective_fderiv_of_value (e := place c) hn
    (F := fun z => linearModel (place c) (d + place c) κ t (shifted (place c) z.1) z.2)
    (fun z => isMonicOfDegree_linearModel (isMonicOfDegree_shifted z.1))
    (fun Q => linearModel_zero) (hs _) fun Q' m' => ?_)
  have h1 : ContDiff ℂ ω fun s : ℂ => Q + s • Q' :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  let A : ℂ → Matrix (Fin 2) (Fin 2) ℂ[X] := fun s => shifted (place c) (Q + s • Q') +
    reduced κ (d + place c) (shifted (place c) (Q + s • Q')) * C.mapMatrix (t • ((s • m') *
      (1 - kernelProjection κ (d + place c) (shifted (place c) (Q + s • Q')))))
  have hA : ∀ a b, IsSmoothFamily fun s => A s a b := fun a b => by
    have h2 := isSmoothFamily_shifted (contDiff_const (c := place c)) h1
    have h3 := contDiff_one_sub_kernelProjection (contDiff_const (c := d + place c))
      (contDiff_const (c := κ)) h2
    have h4 : ∀ i j, ContDiff ℂ ω fun s : ℂ => (t • ((s • m') * (1 -
        kernelProjection κ (d + place c) (shifted (place c) (Q + s • Q'))))) i j := fun i j => by
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      exact contDiff_const.mul
        (ContDiff.sum fun k _ => (contDiff_id.mul contDiff_const).mul (h3 k j))
    exact (h2 a b).add (isSmoothFamily_mul (isSmoothFamily_reduced contDiff_const contDiff_const h2)
      (fun i j => .const (h4 i j)) a b)
  refine ⟨fun a b s => -(value (place c) (A s) * m') a b, fun a b => ?_, fun s a b => ?_,
    fun h => ?_⟩
  · simp only [Matrix.mul_apply]
    exact (ContDiff.sum fun j _ => ((hA a j).eval contDiff_const).mul
      contDiff_const).neg.differentiable (by simp)
  · have h2 : value (place c) ((X - C (place c)) • 1 - C.mapMatrix (s • m')) = -(s • m') := by
      ext i j
      simp [value]
    have h3 : value (place c) (linearModel (place c) (d + place c) κ t
        (shifted (place c) (Q + s • Q')) (s • m')) = value (place c) (A s) * -(s • m') :=
      (value_mul _ _).trans (congrArg (_ * ·) h2)
    rw [h3, mul_neg, Matrix.mul_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have h2 : value (place c) (A 0) * m' = 0 := Matrix.ext fun a b => neg_eq_zero.1 (h a b)
    have h3 : A 0 = shifted (place c) Q := by
      simp only [A, zero_smul, add_zero, zero_mul, smul_zero, map_zero, mul_zero]
    have h4 : IsUnit (value (place c) (A 0)).det := by
      rw [h3, det_value, det_shifted hn hQ, eval_prod]
      refine (Finset.prod_ne_zero_iff.2 fun k _ => ?_).isUnit
      simpa using h0 k
    rw [← Matrix.nonsing_inv_mul_cancel_left _ m' h4, h2, mul_zero]

theorem bijective_fderiv_cubicChart (hn : 1 ≤ n) (hc : Function.Injective c) (hQ : Q ∈ fibre n c)
    (h0 : ∀ k ≠ k₀, c k ≠ 0) :
    Function.Bijective (fderiv ℂ (cubicChart (place c) (c k₀) (rootWeight c k₀)) (Q, 0)) := by
  have hs : Differentiable ℂ (cubicChart (n := n) (place c) (c k₀) (rootWeight c k₀)) :=
    (contDiff_cubicChart.comp
      (contDiff_prodMk_right (place c, c k₀, rootWeight c k₀))).differentiable (by simp)
  have hdet := det_shifted_eq_mul hn hQ k₀
  have hw := rootWeight_mul_eval (k₀ := k₀) hc
  refine bijective_of_injective hn (injective_fderiv_of_value (e := place c) hn
    (F := fun z =>
      cubicModel (place c) (c k₀ + place c) (rootWeight c k₀) (shifted (place c) z.1) z.2)
    (fun z => isMonicOfDegree_cubicModel (isMonicOfDegree_shifted z.1))
    (fun Q => cubicModel_zero) (hs _) fun Q' m' => ?_)
  have h1 : ContDiff ℂ ω fun s : ℂ => Q + s • Q' :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  let S : ℂ → Matrix (Fin 2) (Fin 2) ℂ[X] := fun s => shifted (place c) (Q + s • Q')
  let P : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    kernelProjection (rootWeight c k₀) (c k₀ + place c) (S s)
  let r : ℂ → Matrix (Fin 2) (Fin 2) ℂ[X] := fun s =>
    reduced (rootWeight c k₀) (c k₀ + place c) (S s)
  let A : ℂ → Matrix (Fin 2) (Fin 2) ℂ[X] := fun s => S s * C.mapMatrix (1 - P s) + r s
  have hS : ∀ a b, IsSmoothFamily fun s => S s a b := isSmoothFamily_shifted contDiff_const h1
  have hr : ∀ a b, IsSmoothFamily fun s => r s a b :=
    isSmoothFamily_reduced contDiff_const contDiff_const hS
  have hP : ∀ a b, ContDiff ℂ ω fun s => (1 - P s) a b :=
    contDiff_one_sub_kernelProjection contDiff_const contDiff_const hS
  have hA : ∀ a b, IsSmoothFamily fun s => A s a b := fun a b =>
    (isSmoothFamily_mul hS (fun i j => .const (hP i j)) a b).add (hr a b)
  refine ⟨fun a b s => (value (place c) (A s) * m') a b + c k₀ * ((1 - P s) * m').trace *
    value (place c) (r s) a b, fun a b => ?_, fun s a b => ?_, fun h => ?_⟩
  · simp only [Matrix.mul_apply, Matrix.trace_fin_two]
    exact ((ContDiff.sum fun j _ => ((hA a j).eval contDiff_const).mul contDiff_const).add
      ((contDiff_const.mul ((ContDiff.sum fun j _ => (hP 0 j).mul contDiff_const).add
        (ContDiff.sum fun j _ => (hP 1 j).mul contDiff_const))).mul
          ((hr a b).eval contDiff_const))).differentiable (by simp)
  · have h2 : value (place c) (A s * C.mapMatrix (s • m')) = s • (value (place c) (A s) * m') := by
      rw [value_mul, value_mapMatrix_C, Matrix.mul_smul]
    have h3 : cubicModel (place c) (c k₀ + place c) (rootWeight c k₀) (S s) (s • m') a b =
        (X - C (place c)) * S s a b + (A s * C.mapMatrix (s • m')) a b -
          (X - C (c k₀ + place c)) * C ((1 - P s) * (s • m')).trace * r s a b := rfl
    have h4 := congrFun (congrFun h2 a) b
    change eval (place c) ((A s * C.mapMatrix (s • m')) a b) = s * (value (place c) (A s) * m') a b
      at h4
    change eval (place c) (cubicModel _ _ _ (S s) (s • m') a b) = _
    rw [h3, eval_sub, eval_add, h4, Matrix.mul_smul, Matrix.trace_smul, eval_mul, eval_mul,
      eval_mul]
    change _ = s * (_ + _ * eval (place c) (r s a b))
    simp
    ring
  · have hS0 : S 0 = shifted (place c) Q := by simp only [S, zero_smul, add_zero]
    rw [← hS0] at hdet
    have h2 : A 0 * C.mapMatrix (P 0) = r 0 := (factor_mul hdet hw).1
    have h3 : IsUnit (value (place c) (A 0)).det := by
      have h4 : (A 0).det = _ := det_factor hdet hw
      rw [det_value, h4, eval_prod]
      refine (Finset.prod_ne_zero_iff.2 fun k hk => ?_).isUnit
      simpa using h0 k (Finset.ne_of_mem_erase hk)
    have h4 : value (place c) (r 0) = value (place c) (A 0) * P 0 := by
      rw [← h2, value_mul, value_mapMatrix_C]
    have h5 : m' + (c k₀ * ((1 - P 0) * m').trace) • P 0 = 0 := by
      rw [← Matrix.nonsing_inv_mul_cancel_left _ (m' + _) h3, mul_add, Matrix.mul_smul, ← h4]
      refine (congrArg _ (Matrix.ext fun a b => ?_)).trans (mul_zero _)
      exact h a b
    have h6 : (1 - P 0) * P 0 = 0 := by
      have h7 : P 0 * P 0 = P 0 := kernelProjection_mul_self hdet hw
      rw [sub_mul, one_mul, h7, sub_self]
    have h7 := congrArg (fun M => ((1 - P 0) * M).trace) h5
    simp only [mul_add, Matrix.mul_smul, h6, smul_zero, add_zero, mul_zero, Matrix.trace_zero] at h7
    rwa [h7, mul_zero, zero_smul, add_zero] at h5

end FurtherProofs.SeidelSmith
