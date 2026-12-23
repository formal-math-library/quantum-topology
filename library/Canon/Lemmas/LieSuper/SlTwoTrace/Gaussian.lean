/-
Gaussian moments of orbit averages and Wick pairings.
-/
import Canon.Lemmas.Jacobi.SO3Gaussian
import Canon.Lemmas.LieSuper.SlTwoTrace.Orbit
import Canon.Lemmas.WRT.FormalGauss
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gaussian moments of orbit averages

The Wick pairing of a diagonal matrix takes a monomial to the product of the moments of its
variables. So the moments of an orbit average, with a squared radius added in every variable, are
a multiple of the Wick pairing of the polynomial.

## Main results

* `MvPolynomial.wickPairing_diagonal_monomial`
* `SlTwoTrace.sum_pairing_mul_coeff_orbitAverage`
-/

noncomputable section

open Finset MvPolynomial Nat

namespace SlTwoTrace

/-- The factorial of an even number through the Gaussian moment. -/
theorem gaussMoment_mul_eq_factorial {k : ℕ} (h : Even k) :
    gaussMoment k * (2 ^ (k / 2) * (k / 2)!) = k ! := by
  rw [gaussMoment, if_pos h, ← doubleFactorial_two_mul, Nat.mul_div_cancel' h.two_dvd]
  rcases k with _ | k
  · rfl
  · rw [factorial_eq_mul_doubleFactorial, Nat.add_sub_cancel, Nat.mul_comm]

/-- The moments of a formal Gaussian are products of moments of standard ones. -/
theorem pairing_eq_prod_gaussMoment {σ K : Type*} [Fintype σ] [Field K] [CharZero K] (c : σ → K)
    (e : σ →₀ ℕ) :
    FormalGauss.pairing c e = ∏ i, (gaussMoment (e i) : K) * c i ^ (e i / 2) := by
  refine prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [← gaussMoment_mul_eq_factorial h]
    have := Nat.cast_ne_zero (R := K).2 (e i / 2).factorial_ne_zero
    push_cast
    rw [div_pow]
    field_simp
  · simp [gaussMoment, h]

/-- **The Wick pairing of a diagonal matrix on a monomial.** -/
theorem wickPairing_diagonal_monomial {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [CharZero K] (d : ι → K) (e : ι →₀ ℕ) (r : K) :
    wickPairing (fun x y => Matrix.diagonal d x y) (monomial e r) =
      r * ∏ i, (gaussMoment (e i) : K) * (-d i) ^ (e i / 2) := by
  set Q := quadraticOperator (fun x y => Matrix.diagonal d x y) with hQ
  set ψ : ι → ℕ → K := fun i k => (gaussMoment k : K) * (2 * d i) ^ (k / 2) with hψ
  have hstep : ∀ (e : ι →₀ ℕ) (r : K), Q (monomial e r) = ∑ x,
      monomial (e - Finsupp.single x 1 - Finsupp.single x 1)
        (d x * (r * e x * ((e x - 1 : ℕ) : K))) := fun e r => by
    rw [hQ, quadraticOperator, LinearMap.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [LinearMap.sum_apply, sum_eq_single x
      (fun y _ hy => by rw [Matrix.diagonal_apply_ne _ hy.symm, zero_smul, LinearMap.zero_apply])
      (by simp), Matrix.diagonal_apply_eq, LinearMap.smul_apply, LinearMap.comp_apply,
      Derivation.coeFn_coe, pderiv_monomial, pderiv_monomial, smul_monomial, smul_eq_mul]
    simp
  have key : ∀ (j : ℕ) (e : ι →₀ ℕ) (r : K), constantCoeff ((Q ^ j) (monomial e r)) =
      if ∑ i, e i = 2 * j then r * (j ! : K) * ∏ i, ψ i (e i) else 0 := by
    intro j
    induction j with
    | zero =>
      intro e r
      rw [pow_zero, Module.End.one_apply, constantCoeff_monomial]
      rcases eq_or_ne e 0 with rfl | h
      · simp [ψ, gaussMoment]
      · rw [if_neg h, if_neg fun h' => h (Finsupp.ext fun i =>
          Finset.sum_eq_zero_iff.1 (by simpa using h') i (mem_univ i))]
    | succ j ih =>
      intro e r
      rw [_root_.pow_succ, Module.End.mul_apply, hstep, map_sum, map_sum]
      have hsum : ∀ x, 2 ≤ e x →
          (∑ i, (e - Finsupp.single x 1 - Finsupp.single x 1 : ι →₀ ℕ) i) + 2 = ∑ i, e i :=
        fun x hx => by
          rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x),
            sum_congr rfl (g := fun i => e i) fun i hi => by simp [ne_of_mem_erase hi]]
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
      by_cases he : ∑ i, e i = 2 * (j + 1)
      · have hterm : ∀ x, constantCoeff ((Q ^ j) (monomial
            (e - Finsupp.single x 1 - Finsupp.single x 1 : ι →₀ ℕ)
            (d x * (r * e x * ((e x - 1 : ℕ) : K))))) =
            r * (j ! : K) * ((e x : K) / 2) * ∏ i, ψ i (e i) := fun x => by
          rw [ih]
          by_cases hx : 2 ≤ e x
          · rw [if_pos (by have := hsum x hx; omega),
              ← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ _ (mem_univ x),
              prod_congr rfl (g := fun i => ψ i (e i)) fun i hi => by
                simp [ne_of_mem_erase hi]]
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hx
            simp only [ψ, Finsupp.tsub_apply, Finsupp.single_eq_same, hk, gaussMoment_add_two,
              show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel,
              show (k + 2) / 2 = k / 2 + 1 by omega]
            push_cast
            ring
          · rcases (by omega : e x = 0 ∨ e x = 1) with h | h
            · simp [h]
            · have h0 : ∏ i, ψ i (e i) = 0 :=
                prod_eq_zero (mem_univ x) (by simp [ψ, gaussMoment, h])
              simp [h, h0]
        rw [if_pos he, sum_congr rfl fun x _ => hterm x, ← sum_mul, ← mul_sum, ← sum_div,
          ← Nat.cast_sum, he, Nat.factorial_succ]
        push_cast
        ring
      · rw [if_neg he]
        refine sum_eq_zero fun x _ => ?_
        rw [ih]
        by_cases hx : 2 ≤ e x
        · rw [if_neg (by have := hsum x hx; omega)]
        · rcases (by omega : e x = 0 ∨ e x = 1) with h | h <;> simp [h]
  have hmon : monomial e r = r • monomial e (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hb : wickPairing (fun x y => Matrix.diagonal d x y) (monomial e 1) =
      ((-2 : K)⁻¹ ^ ((∑ i, e i) / 2) / ((∑ i, e i) / 2)!) *
        constantCoeff ((Q ^ ((∑ i, e i) / 2)) (monomial e 1)) := by
    have h := (basisMonomials ι K).constr_basis K (fun s =>
      ((-2 : K)⁻¹ ^ ((∑ i, s i) / 2) / ((∑ i, s i) / 2)!) *
        constantCoeff ((Q ^ ((∑ i, s i) / 2)) (monomial s 1))) e
    rwa [coe_basisMonomials] at h
  rw [hmon, map_smul, smul_eq_mul, hb, key]
  congr 1
  by_cases he : ∀ i, Even (e i)
  · obtain ⟨m, hm⟩ := Finset.even_sum (s := univ) (fun i => e i) fun i _ => he i
    have hs : ∑ i, e i / 2 = (∑ i, e i) / 2 := by
      have h : 2 * ∑ i, e i / 2 = ∑ i, e i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => Nat.mul_div_cancel' (he i).two_dvd
      omega
    have := Nat.cast_ne_zero (R := K).2 ((∑ i, e i) / 2).factorial_ne_zero
    rw [if_pos (by omega), ← hs, ← prod_pow_eq_pow_sum, hs]
    field_simp
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [ψ]
    rw [mul_left_comm, ← mul_pow]
    congr 2
    field_simp
  · obtain ⟨i, hi⟩ := not_forall.1 he
    rw [prod_eq_zero (mem_univ i) (by simp [ψ, gaussMoment, hi]),
      prod_eq_zero (mem_univ i) (by simp [gaussMoment, hi])]
    simp

/-- **The moments of an orbit average and the Wick pairing.** -/
theorem sum_pairing_mul_coeff_orbitAverage {p j : ℕ} (g : Fin p → ℂ) (hg : ∀ x, g x ≠ 0)
    {f : MvPolynomial (Fin p × Fin 3) ℂ} (hf : f.IsHomogeneous (2 * j)) :
    ∑ e ∈ (orbitAverage f).support,
        FormalGauss.pairing (fun x => -2 / g x) (e + Finsupp.equivFunOnFinite.symm fun _ => 2) *
          (orbitAverage f).coeff e =
      (-1 / 2) ^ j * (∏ x, -2 / g x) *
        wickPairing (Jacobi.scalarExtension ℂ p (Matrix.diagonal g)⁻¹) f := by
  set L : MvPolynomial (Fin p) ℂ →ₗ[ℂ] ℂ := (basisMonomials (Fin p) ℂ).constr ℂ fun e =>
    FormalGauss.pairing (fun x => -2 / g x) (e + Finsupp.equivFunOnFinite.symm fun _ => 2)
  have hL : ∀ e r, L (monomial e r) = r * FormalGauss.pairing (fun x => -2 / g x)
      (e + Finsupp.equivFunOnFinite.symm fun _ => 2) := fun e r => by
    have h : monomial e r = r • basisMonomials (Fin p) ℂ e := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul]
    exact congrArg _ ((basisMonomials (Fin p) ℂ).constr_basis ℂ _ e)
  have hA : Jacobi.scalarExtension ℂ p (Matrix.diagonal g)⁻¹ =
      fun a b => Matrix.diagonal (fun c : Fin p × Fin 3 => (g c.1)⁻¹) a b := by
    rw [Matrix.inv_eq_left_inv (show Matrix.diagonal (fun x => (g x)⁻¹) * Matrix.diagonal g = 1 by
      simp [hg])]
    funext a b
    simp only [Jacobi.scalarExtension, Matrix.diagonal_apply, Prod.ext_iff]
    split_ifs <;> first | rfl | tauto
  have hlhs : L (orbitAverage f) = ∑ e ∈ (orbitAverage f).support,
      FormalGauss.pairing (fun x => -2 / g x) (e + Finsupp.equivFunOnFinite.symm fun _ => 2) *
        (orbitAverage f).coeff e := by
    conv_lhs => rw [(orbitAverage f).as_sum, map_sum]
    exact sum_congr rfl fun e _ => by rw [hL, mul_comm]
  rw [← hlhs, hA, f.as_sum]
  simp only [map_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [orbitAverage_monomial, hL, wickPairing_diagonal_monomial, pairing_eq_prod_gaussMoment]
  have hdeg : ∑ x, ∑ a, e (x, a) = 2 * j := by
    rw [← Fintype.sum_prod_type']
    have h := hf (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  by_cases hev : ∀ c, Even (e c)
  · have hd : ∀ x, ∑ a, e (x, a) = 2 * ∑ a, e (x, a) / 2 := fun x => by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => (Nat.mul_div_cancel' (hev _).two_dvd).symm
    have hj : j = ∑ x, ∑ a, e (x, a) / 2 := by
      have h : 2 * j = 2 * ∑ x, ∑ a, e (x, a) / 2 := by
        rw [← hdeg, mul_sum]
        exact sum_congr rfl fun x _ => hd x
      omega
    rw [hj, ← prod_pow_eq_pow_sum, Fintype.prod_prod_type, mul_assoc (coeff e f),
      mul_left_comm ((∏ _, _) * ∏ _, _)]
    congr 1
    simp only [← prod_mul_distrib]
    refine prod_congr rfl fun x _ => ?_
    have hgm : (gaussMoment ((∑ a, e (x, a)) + 2) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (gaussMoment_pos (by rw [hd x]; simp [parity_simps])).ne'
    simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, radialExponent_apply,
      orbitMoment, Nat.cast_prod, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [show (∑ a, e (x, a) + 2) / 2 = (∑ a, e (x, a) / 2) + 1 by rw [hd x]; omega]
    field_simp
    rw [hd x, pow_mul]
    generalize ∑ a, e (x, a) / 2 = s
    generalize ∏ a, (gaussMoment (e (x, a)) : ℂ) = w
    rw [show (Complex.I / 2) ^ 2 = -1 / 4 by rw [div_pow, Complex.I_sq]; norm_num]
    field_simp
    rw [_root_.pow_succ, show ∀ u v t : ℂ, u ^ s * w * (v ^ s * t) = (u * v) ^ s * w * t from
        fun u v t => by ring,
      show -(1 / 4 : ℂ) * -(2 / g x) = -(1 / 2) * -(1 / g x) by ring, mul_pow]
    ring
  · obtain ⟨⟨x, a⟩, hxa⟩ := not_forall.1 hev
    have h0 : orbitMoment (fun b => e (x, b)) = 0 := by
      rw [orbitMoment, prod_eq_zero (mem_univ a) (show gaussMoment (e (x, a)) = 0 from if_neg hxa),
        Nat.cast_zero, mul_zero, zero_div]
    rw [prod_eq_zero (mem_univ x) h0, prod_eq_zero (mem_univ (x, a))
      (show (gaussMoment (e (x, a)) : ℂ) * _ = 0 by simp [gaussMoment, hxa])]
    simp

end SlTwoTrace

end
