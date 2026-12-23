/-
The orbit averages as derivatives of the traces.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.LieSuper.SlTrace.Kernel

/-!
# Orbit averages as derivatives of traces

An operator applied to the weight in the coefficients of the alternant multiplies it by the same
symmetric polynomial in the diagonal variables.  So the orbit average is the trace under the
operators with the parts of the denominator series for symbols, and both are polynomials in the
weight, the orbit average homogeneous.

## Main definitions and results

* `MvPolynomial.coeffwise`: a linear map on the coefficients.
* `SlTrace.orbitPolynomial_monomial_eq_sum`: the orbit average from the trace.
* `SlTrace.diffOperator_sum_X_tracePolynomial`
* `SlTrace.isHomogeneous_orbitPolynomial`
-/

noncomputable section

open Finset

namespace MvPolynomial

variable {σ τ : Type*} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The coefficients of the sum of the images of the monomials. -/
theorem coeff_sum_monomial_map (φ : A →ₗ[R] A) (p : MvPolynomial σ A) (e : σ →₀ ℕ) :
    coeff e (∑ d ∈ p.support, monomial d (φ (p.coeff d))) = φ (p.coeff e) := by
  classical
  rw [coeff_sum, sum_eq_single e (fun d _ hd => by rw [coeff_monomial, if_neg hd])
    (fun h => by rw [notMem_support_iff.1 h, map_zero, map_zero, coeff_zero]), coeff_monomial,
    if_pos rfl]

/-- A linear map applied to every coefficient. -/
def coeffwise (φ : A →ₗ[R] A) : MvPolynomial σ A →ₗ[R] MvPolynomial σ A where
  toFun p := ∑ e ∈ p.support, monomial e (φ (p.coeff e))
  map_add' p q := MvPolynomial.ext _ _ fun e => by
    rw [coeff_sum_monomial_map, coeff_add, coeff_add, coeff_sum_monomial_map,
      coeff_sum_monomial_map, map_add]
  map_smul' r p := MvPolynomial.ext _ _ fun e => by
    rw [coeff_sum_monomial_map, RingHom.id_apply, coeff_smul, coeff_smul, coeff_sum_monomial_map,
      map_smul]

/-- The coefficients of the image. -/
@[simp]
theorem coeff_coeffwise (φ : A →ₗ[R] A) (p : MvPolynomial σ A) (e : σ →₀ ℕ) :
    (coeffwise φ p).coeff e = φ (p.coeff e) :=
  coeff_sum_monomial_map φ p e

/-- The image of a monomial. -/
theorem coeffwise_monomial (φ : A →ₗ[R] A) (e : σ →₀ ℕ) (a : A) :
    coeffwise φ (monomial e a) = monomial e (φ a) := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  simp [coeff_monomial, apply_ite φ]

/-- The image of a composite. -/
theorem coeffwise_mul_apply (φ ψ : Module.End R A) (p : MvPolynomial σ A) :
    coeffwise (φ * ψ) p = coeffwise φ (coeffwise ψ p) :=
  MvPolynomial.ext _ _ fun e => by simp

/-- Multiplication by a polynomial with coefficients in `R` commutes with the maps. -/
theorem coeffwise_map_mul (φ : A →ₗ[R] A) (q : MvPolynomial σ R) (p : MvPolynomial σ A) :
    coeffwise φ (MvPolynomial.map (algebraMap R A) q * p) =
      MvPolynomial.map (algebraMap R A) q * coeffwise φ p := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  simp only [coeff_coeffwise, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul]

/-- Multiplication by a variable commutes with the maps. -/
theorem coeffwise_X_mul (φ : A →ₗ[R] A) (v : σ) (p : MvPolynomial σ A) :
    coeffwise φ (X v * p) = X v * coeffwise φ p := by
  simpa using coeffwise_map_mul φ (X v) p

/-- The derivatives commute with the maps. -/
theorem coeffwise_pderiv (φ : A →ₗ[R] A) (v : σ) (p : MvPolynomial σ A) :
    coeffwise φ (pderiv v p) = pderiv v (coeffwise φ p) :=
  MvPolynomial.ext _ _ fun e => by
    simp only [coeff_coeffwise, coeff_pderiv]
    rw [mul_comm, show ((e v : A) + 1) = algebraMap R A ((e v : R) + 1) by simp, ← Algebra.smul_def,
      map_smul, Algebra.smul_def, mul_comm]

/-- A substitution with coefficients in `R` commutes with the maps. -/
theorem coeffwise_aeval (φ : A →ₗ[R] A) (F : σ → MvPolynomial τ R) (p : MvPolynomial σ A) :
    coeffwise φ (aeval (fun v => MvPolynomial.map (algebraMap R A) (F v)) p) =
      aeval (fun v => MvPolynomial.map (algebraMap R A) (F v)) (coeffwise φ p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial e a =>
    have h : ∀ b : A, aeval (fun v => MvPolynomial.map (algebraMap R A) (F v)) (monomial e b) =
        C b * MvPolynomial.map (algebraMap R A) (e.prod fun v k => F v ^ k) := fun b => by
      rw [aeval_monomial, map_finsuppProd, MvPolynomial.algebraMap_eq]
      simp only [map_pow]
    rw [coeffwise_monomial, h, h, mul_comm, coeffwise_map_mul, ← monomial_zero',
      coeffwise_monomial, monomial_zero', mul_comm]

/-- A derivation on the coefficients is one on the polynomials. -/
theorem coeffwise_derivation_mul (D : Derivation R A A) (p q : MvPolynomial σ A) :
    coeffwise D.toLinearMap (p * q) =
      coeffwise D.toLinearMap p * q + p * coeffwise D.toLinearMap q := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  simp only [coeff_coeffwise, coeff_add, coeff_mul, map_sum, ← sum_add_distrib,
    Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  exact sum_congr rfl fun x _ => by ring

end MvPolynomial

namespace SlTrace

open MvPolynomial MatrixInvariant

/-- A linear map on the coefficients of the coefficients of a series. -/
def seriesOperator {σ A : Type*} [CommRing A] [Algebra ℂ A] (φ : A →ₗ[ℂ] A) :
    PowerSeries (MvPolynomial σ A) →+ PowerSeries (MvPolynomial σ A) where
  toFun S := PowerSeries.mk fun k => coeffwise φ (PowerSeries.coeff k S)
  map_zero' := by ext; simp
  map_add' S T := by ext; simp

@[simp]
theorem coeff_seriesOperator {σ A : Type*} [CommRing A] [Algebra ℂ A] (φ : A →ₗ[ℂ] A) (k : ℕ)
    (S : PowerSeries (MvPolynomial σ A)) :
    PowerSeries.coeff k (seriesOperator φ S) = coeffwise φ (PowerSeries.coeff k S) := by
  simp [seriesOperator]

/-- Series with constant coefficients commute with the operators. -/
theorem seriesOperator_map_mul {σ A : Type*} [CommRing A] [Algebra ℂ A] (φ : A →ₗ[ℂ] A)
    (W : PowerSeries (MvPolynomial σ ℂ)) (S : PowerSeries (MvPolynomial σ A)) :
    seriesOperator φ (PowerSeries.map (MvPolynomial.map (algebraMap ℂ A)) W * S) =
      PowerSeries.map (MvPolynomial.map (algebraMap ℂ A)) W * seriesOperator φ S := by
  ext1 k
  simp only [coeff_seriesOperator, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_map,
    coeffwise_map_mul]

variable (n : ℕ)

/-- An operator on the weight in the exponential of a pairing. -/
theorem seriesOperator_monomial_exp_pairingForm (σ : Equiv.Perm (Fin n)) (u : Fin n →₀ ℕ) :
    seriesOperator (diffOperator (monomial u (1 : ℂ)))
        (PowerSeries.rescale (pairingForm n σ) (PowerSeries.exp _)) =
      PowerSeries.X ^ u.degree * (PowerSeries.C (MvPolynomial.map C (rename σ.symm (monomial u (1 : ℂ)))) *
        PowerSeries.rescale (pairingForm n σ) (PowerSeries.exp _)) := by
  set F : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) :=
    PowerSeries.rescale (pairingForm n σ) (PowerSeries.exp _)
  have hpair : ∀ b, coeffwise (pderiv b (R := ℂ)).toLinearMap (pairingForm n σ) =
      (X (σ.symm b) : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) := fun b => by
    simp only [pairingForm, map_sum, C_mul_X_eq_monomial, coeffwise_monomial,
      Derivation.coeFn_coe]
    rw [sum_eq_single (σ.symm b) (fun i _ hi => by
      rw [pderiv_X_of_ne fun h => hi (by rw [← h, Equiv.symm_apply_apply]), map_zero]) (by simp),
      Equiv.apply_symm_apply, pderiv_X_self]
    rfl
  have hF : ∀ b, seriesOperator (pderiv b (R := ℂ)).toLinearMap F =
      PowerSeries.X * (PowerSeries.C (X (σ.symm b)) * F) := fun b => by
    have hpow : ∀ k : ℕ, coeffwise (pderiv b (R := ℂ)).toLinearMap (pairingForm n σ ^ (k + 1)) =
        ((k + 1 : ℕ) : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) *
          (X (σ.symm b) * pairingForm n σ ^ k) := fun k => by
      induction k with
      | zero => simp [hpair]
      | succ k ih =>
        rw [pow_succ, coeffwise_derivation_mul, ih, hpair]
        push_cast
        ring
    ext1 k
    rw [coeff_seriesOperator]
    rcases k with _ | k
    · refine MvPolynomial.ext _ _ fun e => ?_
      simp [F, PowerSeries.coeff_rescale, coeff_one, apply_ite (pderiv b (R := ℂ))]
    · simp only [F, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin n) ℂ),
        IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial (Fin n) ℂ), MvPolynomial.algebraMap_eq,
        MvPolynomial.algebraMap_eq,
        show C (C (algebraMap ℚ ℂ (1 / (k + 1).factorial))) =
          MvPolynomial.map (algebraMap ℂ (MvPolynomial (Fin n) ℂ))
            (C (algebraMap ℚ ℂ (1 / (k + 1).factorial))) by simp,
        mul_comm, coeffwise_map_mul, hpow, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
        IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin n) ℂ)
          (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)),
        IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial (Fin n) ℂ), MvPolynomial.algebraMap_eq,
        MvPolynomial.algebraMap_eq]
      have h : ((k + 1 : ℕ) : ℂ) * algebraMap ℚ ℂ (1 / (k + 1).factorial) =
          algebraMap ℚ ℂ (1 / k.factorial) := by
        simp only [one_div, map_inv₀, map_natCast]
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero), one_mul]
      rw [← h]
      simp only [map_mul, map_natCast]
      ring
  induction u using Finsupp.induction with
  | zero =>
    have h1 : diffOperator (monomial (0 : Fin n →₀ ℕ) (1 : ℂ)) = 1 := by
      rw [monomial_zero', map_one, map_one]
    ext1 k
    rw [h1, coeff_seriesOperator]
    simp only [map_zero, pow_zero, one_mul, monomial_zero', map_one]
    exact MvPolynomial.ext _ _ fun e => coeff_coeffwise _ _ _
  | single_add i j u hi hj ih =>
    clear hi hj
    induction j with
    | zero => simpa using ih
    | succ j ihj =>
      set v := Finsupp.single i j + u with hv
      have hm : monomial (Finsupp.single i (j + 1) + u) (1 : ℂ) = X i * monomial v 1 := by
        rw [X, monomial_mul, one_mul, hv, ← add_assoc, ← Finsupp.single_add, add_comm 1 j]
      have hd : (Finsupp.single i (j + 1) + u).degree = v.degree + 1 := by
        simp only [hv, map_add, Finsupp.degree_single]
        omega
      have hcomp : seriesOperator (diffOperator (X i * monomial v (1 : ℂ))) F =
          seriesOperator (pderiv i (R := ℂ)).toLinearMap
            (seriesOperator (diffOperator (monomial v (1 : ℂ))) F) := by
        ext1 k
        rw [coeff_seriesOperator, coeff_seriesOperator, coeff_seriesOperator, map_mul,
          coeffwise_mul_apply]
        exact congrArg (fun φ => coeffwise φ _) (LinearMap.ext fun p => diffOperator_X i p)
      rw [hm, hd, hcomp, ihj]
      have hlift : PowerSeries.X ^ v.degree *
          (PowerSeries.C (MvPolynomial.map C (rename σ.symm (monomial v (1 : ℂ)))) * F) =
          PowerSeries.map (MvPolynomial.map (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))
            (PowerSeries.X ^ v.degree * PowerSeries.C (rename σ.symm (monomial v (1 : ℂ)))) * F := by
        rw [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, mul_assoc,
          MvPolynomial.algebraMap_eq]
      rw [hlift, seriesOperator_map_mul, hF, map_mul, map_mul, map_pow, PowerSeries.map_X,
        PowerSeries.map_C, MvPolynomial.algebraMap_eq, map_mul, rename_X, MvPolynomial.map_X,
        map_mul, _root_.pow_succ]
      ring

/-- A symmetric homogeneous operator on the weight in the alternant multiplies it. -/
theorem seriesOperator_alternantSeries {U : MvPolynomial (Fin n) ℂ} {i : ℕ} (hU : U.IsHomogeneous i)
    (hs : U.IsSymmetric) :
    seriesOperator (diffOperator U) (alternantSeries n) =
      PowerSeries.X ^ i * (PowerSeries.C (MvPolynomial.map C U) * alternantSeries n) := by
  rw [alternantSeries, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← map_intCast (PowerSeries.map (MvPolynomial.map (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))),
    seriesOperator_map_mul, map_intCast, mul_left_comm (PowerSeries.C _),
    mul_left_comm (PowerSeries.X ^ i)]
  congr 1
  set F : PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) :=
    PowerSeries.rescale (pairingForm n σ) (PowerSeries.exp _)
  have hterm : seriesOperator (diffOperator U) F = ∑ u ∈ U.support,
      PowerSeries.C (C (C (U.coeff u))) * seriesOperator (diffOperator (monomial u (1 : ℂ))) F := by
    ext1 k
    simp only [map_sum, coeff_seriesOperator, PowerSeries.coeff_C_mul]
    refine MvPolynomial.ext _ _ fun e => ?_
    simp only [coeff_coeffwise, coeff_sum, coeff_C_mul]
    conv_lhs => rw [U.as_sum, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_one (U.coeff u), ← C_mul_monomial, diffOperator_mul, diffOperator_C, mul_one]
  rw [hterm]
  simp only [F, seriesOperator_monomial_exp_pairingForm]
  have hsum : MvPolynomial.map (C : ℂ →+* MvPolynomial (Fin n) ℂ) U = ∑ u ∈ U.support,
      C (C (U.coeff u)) * MvPolynomial.map C (rename σ.symm (monomial u (1 : ℂ))) := by
    conv_lhs => rw [← hs σ.symm, U.as_sum, map_sum, map_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← MvPolynomial.map_C, ← map_mul, ← rename_C σ.symm, ← map_mul, C_mul_monomial, mul_one]
  rw [hsum, map_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hd : u.degree = i := by
    rw [Finsupp.degree_eq_weight_one]
    exact hU (mem_support_iff.1 hu)
  rw [hd, map_mul]
  ring

/-- A map on the weight in the orbit series, from its value on the alternant. -/
theorem orbitFactor_mul_seriesOperator (φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ) :
    PowerSeries.X ^ numPositiveRoots n * (PowerSeries.C (vandermondeProd n _) *
        seriesOperator φ (orbitSeries n)) =
      seriesOperator φ (alternantSeries n) := by
  have h : (PowerSeries.X ^ numPositiveRoots n * PowerSeries.C (vandermondeProd n _) :
      PowerSeries (MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ))) =
        PowerSeries.map (MvPolynomial.map (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))
          (PowerSeries.X ^ numPositiveRoots n * PowerSeries.C (vandermondeProd n ℂ)) := by
    simp [vandermondeProd]
  rw [alternantSeries_eq, ← mul_assoc, ← mul_assoc, h, seriesOperator_map_mul]

/-- **A symmetric homogeneous operator on the weight multiplies the orbit and trace series.** -/
theorem seriesOperator_traceSeries {U : MvPolynomial (Fin n) ℂ} {i : ℕ} (hU : U.IsHomogeneous i)
    (hs : U.IsSymmetric) :
    seriesOperator (diffOperator U) (traceSeries n) =
      PowerSeries.X ^ i * (PowerSeries.C (MvPolynomial.map C U) * traceSeries n) := by
  have horb : seriesOperator (diffOperator U) (orbitSeries n) =
      PowerSeries.X ^ i * (PowerSeries.C (MvPolynomial.map C U) * orbitSeries n) := by
    have h := (orbitFactor_mul_seriesOperator n (diffOperator U)).trans
      (seriesOperator_alternantSeries n hU hs)
    rw [alternantSeries_eq] at h
    refine mul_left_cancel₀ ?_ (mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero)
      (h.trans (by ring)))
    exact fun h0 => vandermondeProd_ne_zero ((map_eq_zero_iff _ PowerSeries.C_injective).1 h0)
  rw [← denominatorLift_mul_traceSeries] at horb
  have h : seriesOperator (diffOperator U) (denominatorLift n * traceSeries n) =
      denominatorLift n * seriesOperator (diffOperator U) (traceSeries n) :=
    seriesOperator_map_mul _ (denominatorSeries n) _
  refine mul_left_cancel₀ (fun h0 => ?_) (h.symm.trans (horb.trans (by ring)))
  have h1 := congrArg PowerSeries.constantCoeff h0
  rw [map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_denominatorSeries, map_one] at h1
  exact one_ne_zero h1

/-- The coefficients of the orbit series are homogeneous in the diagonal variables. -/
theorem isHomogeneous_coeff_orbitSeries (l : ℕ) :
    (PowerSeries.coeff l (orbitSeries n)).IsHomogeneous l := by
  intro e he
  by_contra hne
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hne
  refine he ?_
  have h := congrArg (homogeneousComponent (numPositiveRoots n + e.degree))
    (vandermondeProd_mul_coeff_orbitSeries n l)
  rw [homogeneousComponent_of_mem (isHomogeneous_coeff_alternantSeries n _), if_neg (by omega)] at h
  have hcomp : homogeneousComponent (numPositiveRoots n + e.degree)
      (vandermondeProd n _ * PowerSeries.coeff l (orbitSeries n)) =
      vandermondeProd n _ * homogeneousComponent e.degree (PowerSeries.coeff l (orbitSeries n)) := by
    set p := PowerSeries.coeff l (orbitSeries n)
    conv_lhs => rw [← sum_homogeneousComponent p, mul_sum, map_sum]
    rw [sum_eq_single e.degree]
    · rw [homogeneousComponent_of_mem
        (isHomogeneous_vandermondeProd.mul (homogeneousComponent_isHomogeneous _ p)), if_pos rfl]
    · intro i _ hi
      rw [homogeneousComponent_of_mem
        (isHomogeneous_vandermondeProd.mul (homogeneousComponent_isHomogeneous _ p)),
        if_neg (fun h => hi (by unfold numPositiveRoots at h; omega))]
    · intro hnot
      exact absurd (le_totalDegree (mem_support_iff.2 he)) fun hle => hnot (mem_range.2 (by
        change e.degree ≤ _ at hle
        omega))
  rw [hcomp] at h
  have := congrArg (coeff e) ((mul_eq_zero.1 h).resolve_left vandermondeProd_ne_zero)
  rwa [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this

/-- The part of degree `i` of the denominator series. -/
def denominatorPart (i : ℕ) : MvPolynomial (Fin n) ℂ :=
  PowerSeries.coeff i (denominatorSeries n)

theorem isHomogeneous_denominatorPart (i : ℕ) : (denominatorPart n i).IsHomogeneous i := by
  rw [denominatorPart, denominatorSeries, PowerSeries.coeff_map]
  exact (isHomogeneous_coeff_orbitSeries n i).map _

theorem isSymmetric_denominatorPart (i : ℕ) : (denominatorPart n i).IsSymmetric := fun τ => by
  rw [denominatorPart, denominatorSeries, PowerSeries.coeff_map, ← MvPolynomial.map_rename,
    isSymmetric_coeff_orbitSeries n i τ]

theorem denominatorPart_zero : denominatorPart n 0 = 1 := by
  rw [denominatorPart, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_denominatorSeries]

/-- The orbit series from the derivatives of the trace series. -/
theorem coeff_orbitSeries_eq_sum (k : ℕ) :
    PowerSeries.coeff k (orbitSeries n) = ∑ i ∈ range (k + 1),
      coeffwise (diffOperator (denominatorPart n i)) (PowerSeries.coeff k (traceSeries n)) := by
  rw [← denominatorLift_mul_traceSeries, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  rw [← coeff_seriesOperator, seriesOperator_traceSeries n (isHomogeneous_denominatorPart n i)
    (isSymmetric_denominatorPart n i), PowerSeries.coeff_X_pow_mul', if_pos (by
      simp only [mem_range] at hi; omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  rfl

/-- A map on the weight keeps invariance. -/
theorem coeffwise_mem_invariants (φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    {p : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)}
    (hp : p ∈ invariants (Fin n) (MvPolynomial (Fin n) ℂ)) :
    coeffwise φ p ∈ invariants (Fin n) (MvPolynomial (Fin n) ℂ) := fun a b hab => by
  have h := congrArg (coeffwise φ) (hp a b hab)
  rw [map_zero, adDerivation_apply, map_sum] at h
  rw [adDerivation_apply]
  simpa only [map_sub, coeffwise_X_mul, coeffwise_pderiv] using h

/-- A map on the weight commutes with the restriction. -/
theorem restrict_coeffwise (φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (p : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) :
    MatrixInvariant.restrict (coeffwise φ p) = coeffwise φ (MatrixInvariant.restrict p) := by
  have h := coeffwise_aeval φ (fun p : Fin n × Fin n => if p.1 = p.2 then X p.1 else 0) p
  simp only [apply_ite (MvPolynomial.map (algebraMap ℂ (MvPolynomial (Fin n) ℂ))), MvPolynomial.map_X,
    map_zero] at h
  exact h.symm

/-- The orbit kernel from the derivatives of the trace kernel. -/
theorem orbitKernel_eq_sum (k : ℕ) :
    orbitKernel n k = ∑ i ∈ range (k + 1),
      coeffwise (diffOperator (denominatorPart n i)) (traceKernel n k) := by
  refine (eq_extend _ (sum_mem fun i _ => coeffwise_mem_invariants n _ ?_) ?_).symm
  · exact extend_mem_invariants _
  · simp only [map_sum, restrict_coeffwise, traceKernel, restrict_extend]
    exact (coeff_orbitSeries_eq_sum n k).symm

variable {n} {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin n) (Fin n) ℂ)

/-- A map on the weight commutes with the coordinates. -/
theorem coordinates_coeffwise (φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (p : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) :
    coordinates E (coeffwise φ p) = coeffwise φ (coordinates E p) := by
  have h := coeffwise_aeval φ (fun p : Fin n × Fin n => ∑ a, C (E a p.1 p.2) * X a) p
  simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X] at h
  exact h.symm

/-- A map on the values of a pairing is the map on the kernels. -/
theorem map_kernelPolynomial_monomial (φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (Q : ℕ → MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) (e : ι →₀ ℕ) (r : ℂ) :
    φ (kernelPolynomial E Q (monomial e r)) =
      C (r * ((∏ a, (e a).factorial : ℕ) : ℂ)) *
        coeff e (coordinates E (coeffwise φ (Q e.degree))) := by
  rw [kernelPolynomial_monomial, ← smul_eq_C_mul, map_smul, coordinates_coeffwise, coeff_coeffwise,
    smul_eq_C_mul]

/-- **The orbit average is the trace under the operators of the denominator series.** -/
theorem orbitPolynomial_monomial_eq_sum (e : ι →₀ ℕ) (r : ℂ) :
    orbitPolynomial E (monomial e r) = ∑ i ∈ range (e.degree + 1),
      diffOperator (denominatorPart n i) (tracePolynomial E (monomial e r)) := by
  rw [orbitPolynomial, kernelPolynomial_monomial, orbitKernel_eq_sum, map_sum, coeff_sum, mul_sum]
  exact sum_congr rfl fun i _ => (map_kernelPolynomial_monomial E _ _ e r).symm

/-- An operator of higher degree than the argument kills the trace polynomial. -/
theorem diffOperator_denominatorPart_tracePolynomial_monomial {e : ι →₀ ℕ} {i : ℕ}
    (hi : e.degree < i) (r : ℂ) :
    diffOperator (denominatorPart n i) (tracePolynomial E (monomial e r)) = 0 := by
  have h : coeffwise (diffOperator (denominatorPart n i)) (traceKernel n e.degree) = 0 := by
    refine eq_zero_of_restrict_eq_zero
      (coeffwise_mem_invariants n _ (extend_mem_invariants _)) ?_
    rw [restrict_coeffwise, traceKernel, restrict_extend, ← coeff_seriesOperator,
      seriesOperator_traceSeries n (isHomogeneous_denominatorPart n i)
        (isSymmetric_denominatorPart n i), PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [tracePolynomial, map_kernelPolynomial_monomial, h, map_zero, coeff_zero, mul_zero]

/-- The orbit average as a sum of enough operators on the trace. -/
theorem orbitPolynomial_monomial_eq_sum_of_lt {e : ι →₀ ℕ} {D : ℕ} (hD : e.degree < D) (r : ℂ) :
    orbitPolynomial E (monomial e r) = ∑ i ∈ range D,
      diffOperator (denominatorPart n i) (tracePolynomial E (monomial e r)) := by
  rw [orbitPolynomial_monomial_eq_sum]
  refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
  exact diffOperator_denominatorPart_tracePolynomial_monomial E
    (by simp only [mem_range] at hi; omega) r

/-- For traceless matrices the sum of the derivatives kills the trace polynomials. -/
theorem diffOperator_sum_X_tracePolynomial (hE : ∀ a, Matrix.trace (E a) = 0)
    (f : MvPolynomial ι ℂ) : diffOperator (∑ i, X i) (tracePolynomial E f) = 0 := by
  set U : MvPolynomial (Fin n) ℂ := ∑ i, X i
  have hU : U.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℂ i
  have hs : U.IsSymmetric := fun w => by
    simp only [U, map_sum, rename_X]
    exact Fintype.sum_equiv w _ _ fun i => rfl
  have hk : ∀ k, coordinates E (coeffwise (diffOperator U) (traceKernel n k)) = 0 := fun k => by
    have hmem := coeffwise_mem_invariants n (diffOperator U)
      (extend_mem_invariants (isSymmetric_coeff_traceSeries n k))
    have hres : MatrixInvariant.restrict (coeffwise (diffOperator U) (traceKernel n k)) =
        PowerSeries.coeff k (seriesOperator (diffOperator U) (traceSeries n)) := by
      rw [restrict_coeffwise, traceKernel, restrict_extend, coeff_seriesOperator]
    rw [seriesOperator_traceSeries n hU hs] at hres
    rcases k with _ | k
    · rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at hres
      have h0 : coeffwise (diffOperator U) (traceKernel n 0) = 0 :=
        eq_zero_of_restrict_eq_zero hmem hres
      rw [h0, map_zero]
    rw [pow_one, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul] at hres
    have htr : (∑ i, X (i, i) : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) ∈
        invariants (Fin n) (MvPolynomial (Fin n) ℂ) := by
      have h := trace_pow_mem_invariants (ι := Fin n) (K := MvPolynomial (Fin n) ℂ) 1
      simpa [Matrix.trace] using h
    have h : coeffwise (diffOperator U) (traceKernel n (k + 1)) =
        (∑ i, X (i, i)) * traceKernel n k := by
      refine sub_eq_zero.1 (eq_zero_of_restrict_eq_zero
        (sub_mem hmem (mul_mem htr (extend_mem_invariants _))) ?_)
      rw [map_sub, hres, map_mul, traceKernel, restrict_extend, sub_eq_zero]
      simp [U]
    have h0 : coordinates E (∑ i, X (i, i) : MvPolynomial (Fin n × Fin n) (MvPolynomial (Fin n) ℂ)) =
        0 := by
      simp only [coordinates, map_sum, aeval_X]
      rw [sum_comm]
      refine sum_eq_zero fun a _ => ?_
      rw [← sum_mul, ← map_sum, ← map_sum,
        show ∑ i, E a i i = 0 from hE a, map_zero, map_zero, zero_mul]
    rw [h, map_mul, h0, zero_mul]
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial e r =>
    rw [tracePolynomial, map_kernelPolynomial_monomial, hk, coeff_zero, mul_zero]

/-- The alternant has one degree in the weight. -/
theorem seriesOperator_homogeneousComponent_alternantSeries (m : ℕ) :
    seriesOperator (homogeneousComponent m) (alternantSeries n) =
      PowerSeries.monomial m (PowerSeries.coeff m (alternantSeries n)) := by
  ext1 k
  rw [coeff_seriesOperator, PowerSeries.coeff_monomial]
  refine MvPolynomial.ext _ _ fun e => ?_
  have hk : (coeff e (PowerSeries.coeff k (alternantSeries n))).IsHomogeneous k := by
    rw [coeff_alternantSeries, coeff_sum]
    refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
    rw [coeff_C_mul]
    refine IsHomogeneous.C_mul ?_ _
    induction k generalizing e with
    | zero =>
      rw [pow_zero, coeff_one]
      split_ifs
      exacts [isHomogeneous_one _ _, isHomogeneous_zero _ _ _]
    | succ k ih =>
      rw [pow_succ, coeff_mul]
      refine IsHomogeneous.sum _ _ _ fun x _ => (ih x.1).mul ?_
      rw [pairingForm, coeff_sum]
      refine IsHomogeneous.sum _ _ _ fun i _ => ?_
      rw [coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs <;> simp [isHomogeneous_X, isHomogeneous_zero]
  rw [coeff_coeffwise, homogeneousComponent_of_mem hk]
  by_cases h : m = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- **The orbit average of a monomial is homogeneous in the weight.** -/
theorem isHomogeneous_orbitPolynomial (e : ι →₀ ℕ) (r : ℂ) :
    (orbitPolynomial E (monomial e r)).IsHomogeneous (e.degree + numPositiveRoots n) := by
  intro d hd
  by_contra hne
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hne
  have h0 : coeffwise (homogeneousComponent d.degree) (orbitKernel n e.degree) = 0 := by
    refine eq_zero_of_restrict_eq_zero
      (coeffwise_mem_invariants n _ (extend_mem_invariants _)) ?_
    rw [restrict_coeffwise, orbitKernel, restrict_extend, ← coeff_seriesOperator]
    have h := congrArg (PowerSeries.coeff (e.degree + numPositiveRoots n))
      ((orbitFactor_mul_seriesOperator n (homogeneousComponent d.degree)).trans
        (seriesOperator_homogeneousComponent_alternantSeries d.degree))
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_monomial,
      if_neg (by omega)] at h
    exact (mul_eq_zero.1 h).resolve_left vandermondeProd_ne_zero
  have h := congrArg (coeff d)
    (map_kernelPolynomial_monomial E (homogeneousComponent d.degree) (orbitKernel n) e r)
  rw [h0, map_zero, coeff_zero, mul_zero, coeff_zero, coeff_homogeneousComponent, if_pos rfl] at h
  exact hd h

end SlTrace

end
