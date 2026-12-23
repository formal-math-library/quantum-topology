/-
Properties of the parameter polynomials `Q_ij` of a Cartan datum.
-/
import Canon.KLR.ParameterPolynomials

/-!
# Properties of parameter polynomials

For a choice `Q` of parameter polynomials of a Cartan datum `C`, with Cartan matrix `(c_ij)` and
symmetrizers `d_i`:

* every monomial `u ^ p v ^ q` of `Q_ij` has `p d_i + q d_j = -d_i c_ij`, so that `p ≤ -c_ij`,
  with equality only for `q = 0`;
* the coefficient of `v ^ (-c_ji)` in `Q_ij` is the leading coefficient of `Q_ji`;
* `Q_ij` is constant when `c_ij = 0`;
* the leading coefficient of `Q_ij` is the value `Q_ij(1, 0)`;
* `Q_ij` is homogeneous of degree `-2 (i · j)` for the degrees `i · i` of `u` and `j · j` of
  `v`, in terms of the pairing of the Cartan datum.
-/

namespace KLR

/-- The weighted degree of a monomial in two variables: `p w_0 + q w_1` for `u ^ p v ^ q`. -/
theorem weight_fin_two (w : Fin 2 → ℤ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight w m = (m 0 : ℤ) * w 0 + (m 1 : ℤ) * w 1 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two, nsmul_eq_mul, nsmul_eq_mul]

namespace IsParameterPolynomials

variable {I : Type*} {C : QuantumGroup.CartanDatum I} {k : Type*} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- Every monomial `u ^ p v ^ q` of `Q_ij` has `p d_i + q d_j = -d_i c_ij`. -/
theorem weight_eq (hQ : IsParameterPolynomials C Q) {i j : I} {m : Fin 2 →₀ ℕ}
    (hm : MvPolynomial.coeff m (Q i j) ≠ 0) :
    (m 0 : ℤ) * C.d i + (m 1 : ℤ) * C.d j = -((C.d i : ℤ) * C.cartan i j) := by
  have hij : i ≠ j := fun h => hm (by rw [← h, hQ.diag]; exact MvPolynomial.coeff_zero m)
  have h := hQ.isWeightedHomogeneous i j hij hm
  rw [weight_fin_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

/-- The power of `u` in a monomial of `Q_ij` is at most `-c_ij`. -/
theorem le_of_coeff_ne_zero (hQ : IsParameterPolynomials C Q) {i j : I} {m : Fin 2 →₀ ℕ}
    (hm : MvPolynomial.coeff m (Q i j) ≠ 0) : (m 0 : ℤ) ≤ -C.cartan i j := by
  have h := hQ.weight_eq hm
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hj : (0 : ℤ) ≤ (m 1 : ℤ) * C.d j := by positivity
  have h2 : (m 0 : ℤ) * C.d i ≤ (-C.cartan i j) * C.d i := by linarith
  exact le_of_mul_le_mul_right h2 hd

/-- A monomial of `Q_ij` with the power `-c_ij` of `u` has no power of `v`. -/
theorem eq_zero_of_coeff_ne_zero (hQ : IsParameterPolynomials C Q) {i j : I} {m : Fin 2 →₀ ℕ}
    (hm : MvPolynomial.coeff m (Q i j) ≠ 0) (h0 : (m 0 : ℤ) = -C.cartan i j) : m 1 = 0 := by
  have h := hQ.weight_eq hm
  have hd : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  have h2 : (m 1 : ℤ) * C.d j = 0 := by rw [h0] at h; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 hd.ne'

/-- A monomial of `Q_ij` without power of `v` is `u ^ (-c_ij)`. -/
theorem eq_single_of_coeff_ne_zero (hQ : IsParameterPolynomials C Q) {i j : I} {m : Fin 2 →₀ ℕ}
    (hm : MvPolynomial.coeff m (Q i j) ≠ 0) (h1 : m 1 = 0) :
    m = Finsupp.single 0 (-C.cartan i j).toNat := by
  have h := hQ.weight_eq hm
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have h2 : (m 0 : ℤ) * C.d i = (-C.cartan i j) * C.d i := by
    rw [h1] at h
    push_cast at h
    linarith
  have h3 : (m 0 : ℤ) = -C.cartan i j := mul_right_cancel₀ hd.ne' h2
  have h4 : m 0 = (-C.cartan i j).toNat := by omega
  ext a
  fin_cases a
  · simpa using h4
  · simpa using h1

/-- The coefficient of `v ^ a` in `Q_ij` is the coefficient of `u ^ a` in `Q_ji`. -/
theorem coeff_single_one (hQ : IsParameterPolynomials C Q) (i j : I) (a : ℕ) :
    MvPolynomial.coeff (Finsupp.single 1 a) (Q i j) =
      MvPolynomial.coeff (Finsupp.single 0 a) (Q j i) := by
  have h := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
    (Equiv.injective _) (Q j i) (Finsupp.single 0 a)
  rw [← hQ.symm j i, Finsupp.mapDomain_single, Equiv.swap_apply_left] at h
  exact h

/-- The coefficient of `v ^ (-c_ji)` in `Q_ij` is a unit: it is the leading coefficient of
`Q_ji`. -/
theorem isUnit_coeff_single_one (hQ : IsParameterPolynomials C Q) {i j : I} (hij : i ≠ j) :
    IsUnit (MvPolynomial.coeff (Finsupp.single 1 (-C.cartan j i).toNat) (Q i j)) := by
  rw [hQ.coeff_single_one]
  exact hQ.isUnit_coeff j i hij.symm

/-- If `c_ij = 0` then `Q_ij` is constant. -/
theorem eq_C_of_cartan_eq_zero (hQ : IsParameterPolynomials C Q) {i j : I}
    (h : C.cartan i j = 0) : Q i j = MvPolynomial.C (MvPolynomial.coeff 0 (Q i j)) := by
  ext m
  rw [MvPolynomial.coeff_C]
  by_cases hm : 0 = m
  · rw [if_pos hm, hm]
  · rw [if_neg hm]
    by_contra hne
    have h1 := hQ.weight_eq hne
    rw [h, mul_zero, neg_zero] at h1
    have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    have h0 : (0 : ℤ) ≤ (m 0 : ℤ) * C.d i := by positivity
    have h0' : (0 : ℤ) ≤ (m 1 : ℤ) * C.d j := by positivity
    have e0 : (m 0 : ℤ) * C.d i = 0 := by linarith
    have e1 : (m 1 : ℤ) * C.d j = 0 := by linarith
    have f0 : m 0 = 0 := by
      rcases mul_eq_zero.1 e0 with h3 | h3
      · exact_mod_cast h3
      · exact absurd h3 hdi.ne'
    have f1 : m 1 = 0 := by
      rcases mul_eq_zero.1 e1 with h3 | h3
      · exact_mod_cast h3
      · exact absurd h3 hdj.ne'
    refine hm ?_
    ext a
    fin_cases a
    · simpa using f0.symm
    · simpa using f1.symm

/-- The leading coefficient of `Q_ij` is the value `Q_ij(1, 0)`. -/
theorem eval_one_zero (hQ : IsParameterPolynomials C Q) (i j : I) :
    MvPolynomial.eval ![1, 0] (Q i j) =
      MvPolynomial.coeff (Finsupp.single 0 (-C.cartan i j).toNat) (Q i j) := by
  rw [MvPolynomial.eval_eq']
  by_cases hs : Finsupp.single 0 (-C.cartan i j).toNat ∈ (Q i j).support
  · rw [Finset.sum_eq_single_of_mem _ hs]
    · simp [Fin.prod_univ_two]
    · intro m hm hne
      have hm' := MvPolynomial.mem_support_iff.1 hm
      have h1 : m 1 ≠ 0 := fun h1 => hne (hQ.eq_single_of_coeff_ne_zero hm' h1)
      simp [Fin.prod_univ_two, h1]
  · rw [MvPolynomial.notMem_support_iff.1 hs]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := MvPolynomial.mem_support_iff.1 hm
    have h1 : m 1 ≠ 0 := fun h1 => hs (hQ.eq_single_of_coeff_ne_zero hm' h1 ▸ hm)
    simp [Fin.prod_univ_two, h1]

/-- In terms of the pairing `i · j = d_i c_ij` of the Cartan datum, `Q_ij` is homogeneous of
degree `-2 (i · j)` when `u` has degree `i · i` and `v` has degree `j · j`. -/
theorem isWeightedHomogeneous_pairing (hQ : IsParameterPolynomials C Q) (i j : I) :
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
      (-(2 * C.pairing i j)) := by
  have hw : ![C.pairing i i, C.pairing j j] = ![2 * (C.d i : ℤ), 2 * (C.d j : ℤ)] := by
    simp [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  have hd : -(2 * C.pairing i j) = -(2 * (C.d i : ℤ) * C.cartan i j) := by
    rw [QuantumGroup.CartanDatum.pairing, mul_assoc]
  rw [hw, hd]
  by_cases hij : i = j
  · rw [← hij, hQ.diag]
    exact MvPolynomial.isWeightedHomogeneous_zero k _ _
  · exact hQ.isWeightedHomogeneous i j hij

end IsParameterPolynomials

end KLR
