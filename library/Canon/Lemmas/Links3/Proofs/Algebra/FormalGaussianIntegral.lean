import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.GaussSeries
import Canon.Published3.Algebra.FormalGaussianIntegral

/-!
# Gaussian integration of polynomials: two versions that agree

The proofs on central elements of quantum groups use a functional
`Canon.CartanDatum.gaussPoly` on polynomials in the variables `Y i`, with series in `t` as values:
the exponential of `-ε / 2 ∑ (α_i | α_j) ∂_i ∂_j - t ∑ d_i ∂_i` at the origin. The official formal
Gaussian integral of a polynomial has no linear term in the exponent. The linear term translates the
polynomial: the functional is the Gaussian integral of `p (Y - t d)`, for the matrix
`-ε (α_i | α_j)`.

## Main results

* `Published3.Links.FormalGaussianIntegral.coeff_gaussPoly_map`: the coefficients of the functional
  are formal Gaussian integrals.
* `Published3.Links.FormalGaussianIntegral.constantCoeff_gaussPoly`: the constant term is the formal
  Gaussian integral of the polynomial itself.
-/

open Canon MvPolynomial Finset
open scoped PowerSeries

namespace Published3.Links.FormalGaussianIntegral

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [CommRing k] [Algebra ℚ k]

omit [Fintype I] in
/-- Partial derivatives commute. -/
theorem commute_pderiv {R : Type*} [CommRing R] (a b : I) :
    Commute (pderiv (R := R) a).toLinearMap (pderiv (R := R) b).toLinearMap := by
  classical
  have h : ⁅pderiv (R := R) a, pderiv (R := R) b⁆ = 0 := derivation_ext fun i => by
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  refine LinearMap.ext fun p => ?_
  have hp := DFunLike.congr_fun h p
  rw [Derivation.commutator_apply] at hp
  exact sub_eq_zero.mp hp

variable (D k) in
/-- The commutator of the operator of the functional with the variable `Y a`. -/
noncomputable def shift (ε : ℤˣ) (a : I) : Module.End k⟦X⟧ (MvPolynomial I k⟦X⟧) :=
  ∑ b, PowerSeries.C (-((ε : ℤ) * D.dot a b : ℤ) : k) • (pderiv b).toLinearMap +
    (PowerSeries.X * PowerSeries.C (-(D.d a : k))) • 1

/-- It commutes with the operator. -/
theorem commute_gaussOperator_shift (ε : ℤˣ) (a : I) :
    Commute (D.gaussOperator k ε) (shift D k ε a) := by
  have h1 : ∀ b, Commute (pderiv (R := k⟦X⟧) b).toLinearMap (shift D k ε a) := fun b =>
    (Commute.sum_right _ _ _ fun c _ => (commute_pderiv b c).smul_right _).add_right
      ((Commute.one_right _).smul_right _)
  exact (Commute.sum_left _ _ _ fun b _ => Commute.sum_left _ _ _ fun c _ =>
    ((h1 b).mul_left (h1 c)).smul_left _).add_left
      (Commute.sum_left _ _ _ fun b _ => (h1 b).smul_left _)

omit [Fintype I] in
/-- `∂_b (x_a p) = x_a ∂_b p + δ_ab p`. -/
theorem pderiv_X_mul [DecidableEq I] {R : Type*} [CommRing R] (a b : I) (p : MvPolynomial I R) :
    pderiv b (X a * p) = X a * pderiv b p + if b = a then p else 0 := by
  rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul]
  simp only [eq_comm (a := a), mul_ite, mul_one, mul_zero]

/-- The commutator with a variable. -/
theorem gaussOperator_X_mul (ε : ℤˣ) (a : I) (q : MvPolynomial I k⟦X⟧) :
    D.gaussOperator k ε (X a * q) = X a * D.gaussOperator k ε q + shift D k ε a q := by
  classical
  have h : ∀ b c : I, pderiv b (pderiv c (X a * q)) = X a * pderiv b (pderiv c q) +
      ((if b = a then pderiv c q else 0) + if c = a then pderiv b q else 0) := fun b c => by
    rw [pderiv_X_mul, map_add, pderiv_X_mul, apply_ite (pderiv b), map_zero, add_assoc]
  have half : algebraMap ℚ k (1 / 2) + algebraMap ℚ k (1 / 2) = 1 := by
    rw [← map_add, add_halves, map_one]
  have h2 : ∀ b : I, PowerSeries.C (-((ε : ℤ) * D.dot a b : ℤ) : k) =
      PowerSeries.C (-algebraMap ℚ k (1 / 2) * (((ε : ℤ) * D.dot a b : ℤ) : k)) +
        PowerSeries.C (-algebraMap ℚ k (1 / 2) * (((ε : ℤ) * D.dot b a : ℤ) : k)) := fun b => by
    rw [← map_add, D.dot_comm b a, ← add_mul, ← neg_add, half, neg_one_mul]
  simp only [CartanDatum.gaussOperator, shift, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, Derivation.coeFn_coe, h]
  simp only [h2, pderiv_X_mul, smul_add, add_smul, smul_ite, smul_zero, sum_add_distrib,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, mul_add, mul_sum, mul_smul_comm,
    Module.End.one_apply]
  abel

/-- The commutator of a power with a variable. -/
theorem gaussOperator_pow_X_mul (ε : ℤˣ) (a : I) (n : ℕ) (q : MvPolynomial I k⟦X⟧) :
    (D.gaussOperator k ε ^ (n + 1)) (X a * q) = X a * (D.gaussOperator k ε ^ (n + 1)) q +
      (n + 1) • (D.gaussOperator k ε ^ n) (shift D k ε a q) := by
  induction n with
  | zero => simp [gaussOperator_X_mul]
  | succ n ih =>
    have h := LinearMap.congr_fun ((commute_gaussOperator_shift (D := D) (k := k) ε a).pow_left
      (n + 1)).eq q
    have hp : ∀ m r, D.gaussOperator k ε ((D.gaussOperator k ε ^ m) r) =
        (D.gaussOperator k ε ^ (m + 1)) r := fun m r => by rw [pow_succ', Module.End.mul_apply]
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [← hp, ih, map_add, gaussOperator_X_mul, ← h, map_nsmul, hp, hp, add_assoc, ← succ_nsmul']

/-- The recursion for the terms of the functional. -/
theorem gaussTerm_X_mul (ε : ℤˣ) (a : I) (n : ℕ) (p : MvPolynomial I k) :
    D.gaussTerm ε (n + 1) (X a * p) =
      ∑ b, PowerSeries.C (-((ε : ℤ) * D.dot a b : ℤ) : k) * D.gaussTerm ε n (pderiv b p) +
        PowerSeries.X * PowerSeries.C (-(D.d a : k)) * D.gaussTerm ε n p := by
  have hn : algebraMap ℚ k (((n + 1).factorial : ℚ)⁻¹) * (n + 1 : ℕ) =
      algebraMap ℚ k ((n.factorial : ℚ)⁻¹) := by
    rw [← map_natCast (algebraMap ℚ k), ← map_mul, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
  have h : constantCoeff ((D.gaussOperator k ε ^ n) (shift D k ε a (map PowerSeries.C p))) =
      ∑ b, PowerSeries.C (-((ε : ℤ) * D.dot a b : ℤ) : k) *
        constantCoeff ((D.gaussOperator k ε ^ n) (map PowerSeries.C (pderiv b p))) +
      PowerSeries.X * PowerSeries.C (-(D.d a : k)) *
        constantCoeff ((D.gaussOperator k ε ^ n) (map PowerSeries.C p)) := by
    simp only [shift, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, Module.End.one_apply, map_add, map_sum, map_smul, constantCoeff_smul,
      smul_eq_mul, pderiv_map]
  simp only [CartanDatum.gaussTerm, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_X,
    gaussOperator_pow_X_mul, map_add, constantCoeff_X, zero_mul, zero_add, ← hn, h, map_natCast,
    nsmul_eq_mul, mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun b _ => by ring
  · ring

variable {R : Type*} [Field R]

omit [Fintype I] in
variable (D R) in
/-- The polynomial `p (Y - t d)` as a series in `t`. -/
noncomputable def translate : MvPolynomial I R →ₐ[R] (MvPolynomial I R)⟦X⟧ :=
  aeval fun i => PowerSeries.C (X i) - D.d i • PowerSeries.X

omit [Fintype I] in
/-- The constant term of a translated product with a variable. -/
theorem coeff_zero_translate_X_mul (a : I) (p : MvPolynomial I R) :
    PowerSeries.coeff 0 (translate D R (X a * p)) =
      X a * PowerSeries.coeff 0 (translate D R p) := by
  simp [translate]

omit [Fintype I] in
/-- The other coefficients of a translated product with a variable. -/
theorem coeff_succ_translate_X_mul (a : I) (n : ℕ) (p : MvPolynomial I R) :
    PowerSeries.coeff (n + 1) (translate D R (X a * p)) =
      X a * PowerSeries.coeff (n + 1) (translate D R p) -
        D.d a • PowerSeries.coeff n (translate D R p) := by
  rw [map_mul, translate, aeval_X, sub_mul, map_sub, PowerSeries.coeff_C_mul, smul_mul_assoc,
    map_nsmul, PowerSeries.coeff_succ_X_mul]

omit [Fintype I] in
/-- Translations commute with derivatives. -/
theorem pderiv_coeff_translate (b : I) (n : ℕ) (p : MvPolynomial I R) :
    pderiv b (PowerSeries.coeff n (translate D R p)) =
      PowerSeries.coeff n (translate D R (pderiv b p)) := by
  classical
  induction p using MvPolynomial.induction_on generalizing n with
  | C r => simp [translate, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, apply_ite]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    rw [mul_comm p, pderiv_X_mul, map_add, map_add]
    obtain _ | n := n
    · rw [coeff_zero_translate_X_mul, coeff_zero_translate_X_mul, pderiv_X_mul, hp]
      split_ifs <;> simp
    · rw [coeff_succ_translate_X_mul, coeff_succ_translate_X_mul, map_sub, pderiv_X_mul, hp,
        map_nsmul, hp]
      split_ifs <;> simp [sub_add_eq_add_sub]

variable (D R) in
/-- The matrix of the Gaussian integral, with the entries `-ε (α_i | α_j)`. -/
def gaussMatrix (ε : ℤˣ) : Matrix I I R :=
  Matrix.of fun i j => (-((ε : ℤ) * D.dot i j) : ℤ)

variable [CharZero R] [Algebra R k]

/-- The recursion for the formal Gaussian integrals is that of the terms of the functional. -/
theorem coeff_sum_gaussTerm_X_mul {ε : ℤˣ} {N : ℕ} {p : MvPolynomial I R}
    (h : ∀ b n, PowerSeries.coeff n (∑ j ∈ range N, D.gaussTerm ε j
      (map (algebraMap R k) (pderiv b p))) = algebraMap R k (formalGaussianIntegral
        (gaussMatrix D R ε) (PowerSeries.coeff n (translate D R (pderiv b p)))))
    (h' : ∀ n, PowerSeries.coeff n (∑ j ∈ range N, D.gaussTerm ε j (map (algebraMap R k) p)) =
      algebraMap R k (formalGaussianIntegral (gaussMatrix D R ε)
        (PowerSeries.coeff n (translate D R p)))) (a : I) (n : ℕ) :
    PowerSeries.coeff n (∑ j ∈ range (N + 1), D.gaussTerm ε j (map (algebraMap R k) (X a * p))) =
      algebraMap R k (formalGaussianIntegral (gaussMatrix D R ε)
        (PowerSeries.coeff n (translate D R (X a * p)))) := by
  have hP : (gaussMatrix D R ε).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [gaussMatrix, D.dot_comm i j]
  have hW : ∀ q, formalGaussianIntegral (gaussMatrix D R ε) (X a * q) =
      ∑ b, gaussMatrix D R ε a b * formalGaussianIntegral (gaussMatrix D R ε) (pderiv b q) :=
    fun q => (FormalGaussian.gaussianAverage_X_mul _ hP a q).trans <| by
      change formalGaussianIntegral _ _ = _
      simp only [map_sum, map_smul, smul_eq_mul]
  have h0 : D.gaussTerm ε 0 (X a * map (algebraMap R k) p) = 0 := by
    simp [CartanDatum.gaussTerm]
  have h1 : ∑ j ∈ range (N + 1), D.gaussTerm ε j (map (algebraMap R k) (X a * p)) =
      ∑ b, PowerSeries.C (-((ε : ℤ) * D.dot a b : ℤ) : k) *
          ∑ j ∈ range N, D.gaussTerm ε j (map (algebraMap R k) (pderiv b p)) +
        PowerSeries.X * PowerSeries.C (-(D.d a : k)) *
          ∑ j ∈ range N, D.gaussTerm ε j (map (algebraMap R k) p) := by
    rw [map_mul, map_X, sum_range_succ', h0, add_zero]
    simp only [gaussTerm_X_mul, sum_add_distrib, mul_sum, pderiv_map]
    rw [sum_comm]
  have h2 : ∀ b, algebraMap R k (gaussMatrix D R ε a b) = -((ε : ℤ) * D.dot a b : ℤ) := fun b => by
    simp [gaussMatrix]
  rw [h1, map_add, map_sum, mul_assoc]
  obtain _ | n := n
  · rw [coeff_zero_translate_X_mul, hW]
    simp only [PowerSeries.coeff_C_mul, h, pderiv_coeff_translate, PowerSeries.coeff_zero_X_mul,
      map_sum, map_mul, h2, add_zero]
  · rw [coeff_succ_translate_X_mul, map_sub, hW, map_nsmul, map_sub, map_nsmul, nsmul_eq_mul,
      sub_eq_add_neg, ← neg_mul]
    simp only [PowerSeries.coeff_C_mul, h, h', pderiv_coeff_translate, PowerSeries.coeff_succ_X_mul,
      map_sum, map_mul, h2]

/-- The functional at a monomial. -/
theorem coeff_sum_gaussTerm_monomial (ε : ℤˣ) {m N : ℕ} (hN : m < N) {κ : I →₀ ℕ}
    (hκ : κ.degree = m) (r : R) (n : ℕ) :
    PowerSeries.coeff n (∑ j ∈ range N, D.gaussTerm ε j (map (algebraMap R k) (monomial κ r))) =
      algebraMap R k (formalGaussianIntegral (gaussMatrix D R ε)
        (PowerSeries.coeff n (translate D R (monomial κ r)))) := by
  induction m using Nat.strong_induction_on generalizing κ N n r with
  | _ m ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hN)
    by_cases h0 : κ = 0
    · subst h0
      have h1 : ∀ j, D.gaussTerm (k := k) ε (j + 1) (C (algebraMap R k r)) = 0 := fun j => by
        have h : D.gaussOperator k ε (C (PowerSeries.C (algebraMap R k r))) = 0 := by
          simp [CartanDatum.gaussOperator]
        simp [CartanDatum.gaussTerm, pow_succ, h]
      have h2 : formalGaussianIntegral (gaussMatrix D R ε) (C r) = r := by
        simp [formalGaussianIntegral, gaussianAverage]
      rw [monomial_zero', map_C, sum_range_succ', sum_congr rfl fun j _ => h1 j]
      by_cases hn : n = 0 <;> simp [CartanDatum.gaussTerm, translate, PowerSeries.algebraMap_apply,
        PowerSeries.coeff_C, hn, h2]
    · obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp h0
      have hκa : Finsupp.single a 1 + (κ - Finsupp.single a 1) = κ :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr ha))
      have hdeg : (κ - Finsupp.single a 1).degree + 1 = m := by
        rw [← hκ, ← hκa, map_add, Finsupp.degree_single, add_comm, hκa]
      have hX : monomial κ r = X a * monomial (κ - Finsupp.single a 1) r := by
        rw [X, monomial_mul, one_mul, hκa]
      rw [hX]
      refine coeff_sum_gaussTerm_X_mul (fun b n => ?_)
        (fun n => ih _ (by omega) (by omega) rfl r n) a n
      rw [pderiv_monomial]
      have h1 := Finsupp.degree_mono (tsub_le_self (a := κ - Finsupp.single a 1)
        (b := Finsupp.single b 1))
      exact ih _ (by omega) (by omega) rfl _ n

/-- **The functional is a Gaussian integral.** The coefficient of `t ^ n` in the value at a
polynomial `p` is the official formal Gaussian integral of the coefficient of `t ^ n` in the
translated polynomial `p (Y - t d)`. The functional is defined over any `ℚ`-algebra `k`, and `p` has
coefficients in a field `R`, for which `k` is an algebra. -/
theorem coeff_gaussPoly_map (ε : ℤˣ) (p : MvPolynomial I R) (n : ℕ) :
    PowerSeries.coeff n (D.gaussPoly k ε (map (algebraMap R k) p)) =
      algebraMap R k (formalGaussianIntegral (gaussMatrix D R ε)
        (PowerSeries.coeff n (translate D R p))) := by
  induction p using MvPolynomial.induction_on' with
  | monomial κ r =>
    rw [← coeff_sum_gaussTerm_monomial (D := D) ε κ.degree.lt_succ_self rfl r n, map_monomial,
      CartanDatum.gaussPoly_of_isHomogeneous ε (isHomogeneous_monomial _ rfl)]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The functional over a field. -/
theorem coeff_gaussPoly {F : Type*} [Field F] [Algebra ℚ F] (ε : ℤˣ) (p : MvPolynomial I F)
    (n : ℕ) : PowerSeries.coeff n (D.gaussPoly F ε p) =
      formalGaussianIntegral (gaussMatrix D F ε) (PowerSeries.coeff n (translate D F p)) := by
  have := algebraRat.charZero F
  simpa [MvPolynomial.map_id] using coeff_gaussPoly_map (D := D) (k := F) ε p n

/-- At `t = 0` the functional is the official formal Gaussian integral of the polynomial itself. -/
theorem constantCoeff_gaussPoly {F : Type*} [Field F] [Algebra ℚ F] (ε : ℤˣ)
    (p : MvPolynomial I F) : PowerSeries.constantCoeff (D.gaussPoly F ε p) =
      formalGaussianIntegral (gaussMatrix D F ε) p := by
  have h : PowerSeries.coeff 0 (translate D F p) = p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [translate, PowerSeries.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p a hp => rw [mul_comm, coeff_zero_translate_X_mul, hp]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gaussPoly, h]

end Published3.Links.FormalGaussianIntegral
