/-
The Gaussian moments of the orbit averages of `sl_n` are Wick pairings.
-/
import Canon.Lemmas.LieSuper.SlTrace.Colours
import Canon.Lemmas.LieSuper.SlTwoTrace.Gaussian
import Canon.Lemmas.WRT.GaussianShift.Expectation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Gaussian moments of orbit averages

The expectation in the weight of the Vandermonde product times the alternant is, by Stein's
recursion, the Vandermonde product times the exponential of the squared length of the traceless
part.  So the Weyl denominator times the orbit averages of a monomial has for its expectation the
moment of that monomial in orthonormal coordinates.

## Main results

* `SlTrace.expectation_weylDenominator_mul_orbitColours`
* `SlTrace.sum_pairing_mul_coeff_orbitColours`
-/

noncomputable section

open Finset MvPolynomial FormalGauss MatrixInvariant

namespace SlTrace

variable {n : ℕ} (w : ℂ)

/-- The traceless part of a diagonal variable. -/
def tracelessVar (n : ℕ) (k : Fin n) : MvPolynomial (Fin n) ℂ :=
  X k - C (n : ℂ)⁻¹ * ∑ i, X i

/-- The terms of the translate of a polynomial along the traceless diagonal, under a form `M`. -/
def shiftPart (M : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ) :
    ℕ → MvPolynomial (Fin n) ℂ → MvPolynomial (Fin n) ℂ
  | 0, Q => C (M Q)
  | j + 1, Q =>
    C (w / ((j + 1 : ℕ) : ℂ)) * ∑ k, tracelessVar n k * shiftPart M j (pderiv k Q)

variable {w} {M : MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ}

/-- A degree above that of the polynomial gives nothing. -/
theorem shiftPart_eq_zero {j d : ℕ} {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous d)
    (h : d < j) : shiftPart w M j Q = 0 := by
  induction j generalizing d Q with
  | zero => omega
  | succ j ih =>
    rw [shiftPart, sum_eq_zero fun k _ => ?_, mul_zero]
    rcases d with _ | d
    · have hQ0 : pderiv k Q = 0 := by
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hQ
        rw [hQ, pderiv_C]
      have hz : shiftPart w M j (0 : MvPolynomial (Fin n) ℂ) = 0 := by
        clear ih h
        induction j with
        | zero => simp [shiftPart]
        | succ j ih => simp [shiftPart, ih]
      rw [hQ0, hz, mul_zero]
    · rw [ih (MatrixInvariant.isHomogeneous_pderiv hQ k) (by omega), mul_zero]

/-- The shift parts are homogeneous. -/
theorem isHomogeneous_shiftPart (j : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    (shiftPart w M j Q).IsHomogeneous j := by
  induction j generalizing Q with
  | zero => exact isHomogeneous_C _ _
  | succ j ih =>
    rw [shiftPart]
    refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun k _ => ?_) _
    rw [add_comm j 1]
    refine IsHomogeneous.mul ((isHomogeneous_X ℂ k).sub ?_) (ih _)
    exact (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℂ i).C_mul _

/-- The shift part of the full degree is the polynomial at the traceless diagonal. -/
theorem shiftPart_self (hM : M 1 = 1) (d : ℕ) {Q : MvPolynomial (Fin n) ℂ}
    (hQ : Q.IsHomogeneous d) :
    shiftPart w M d Q = C (w ^ d) * aeval (tracelessVar n) Q := by
  induction d generalizing Q with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hQ
    obtain ⟨c, rfl⟩ : ∃ c, Q = C c := ⟨_, hQ⟩
    rw [shiftPart, show M (C c) = c by
      rw [← mul_one (C c), ← smul_eq_C_mul, map_smul, hM, smul_eq_mul, mul_one]]
    simp
  | succ d ih =>
    rw [shiftPart, sum_congr rfl fun k _ => by
      rw [ih (by simpa using MatrixInvariant.isHomogeneous_pderiv hQ k), mul_left_comm], ← mul_sum]
    have he := congrArg (aeval (tracelessVar n)) hQ.sum_X_mul_pderiv
    simp only [map_sum, map_mul, aeval_X, map_nsmul] at he
    rw [he, nsmul_eq_mul, ← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ), ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
    congr 2
    have h1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 d.succ_ne_zero
    field_simp
    ring

/-- The shift parts are equivariant for a form invariant under permutations. -/
theorem rename_shiftPart (hM : ∀ τ P, M (rename (τ : Equiv.Perm (Fin n)) P) = M P)
    (τ : Equiv.Perm (Fin n)) (j : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    rename τ (shiftPart w M j Q) = shiftPart w M j (rename τ Q) := by
  induction j generalizing Q with
  | zero => rw [shiftPart, shiftPart, rename_C, hM]
  | succ j ih =>
    rw [shiftPart, shiftPart, map_mul, rename_C, map_sum]
    congr 1
    refine Fintype.sum_equiv τ _ _ fun k => ?_
    rw [map_mul, ih, MatrixInvariant.pderiv_rename_perm]
    congr 1
    simp only [tracelessVar, map_sub, map_mul, rename_C, rename_X, map_sum]
    congr 2
    exact Fintype.sum_equiv τ _ _ fun i => rfl

/-- For the Vandermonde product only the shift part of the full degree remains. -/
theorem shiftPart_vandermondeProd (hG : IsWeightGaussian w M) (hM : M 1 = 1) (j : ℕ) :
    shiftPart w M j (vandermondeProd n ℂ) =
      if j = numPositiveRoots n then C (w ^ j) * vandermondeProd n ℂ else 0 := by
  rcases lt_trichotomy j (numPositiveRoots n) with h | rfl | h
  · rw [if_neg h.ne]
    refine eq_zero_of_antisymmetric_of_degree_lt (fun a b hab => ?_)
      (isHomogeneous_shiftPart j _) h
    rw [rename_shiftPart (hG.rename_perm hM), rename_vandermondeProd, Equiv.Perm.sign_swap hab,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul]
    have : ∀ j (Q : MvPolynomial (Fin n) ℂ), shiftPart w M j (-Q) = -shiftPart w M j Q := by
      intro j
      induction j with
      | zero => intro Q; simp [shiftPart]
      | succ j ih => intro Q; simp [shiftPart, ih]
    exact this j _
  · rw [if_pos rfl, shiftPart_self hM _ isHomogeneous_vandermondeProd]
    congr 1
    simp only [vandermondeProd, map_prod, map_sub, aeval_X, tracelessVar]
    exact prod_congr rfl fun p _ => sub_sub_sub_cancel_right _ _ _
  · rw [if_neg h.ne', shiftPart_eq_zero isHomogeneous_vandermondeProd h]

variable (n) in
/-- Half the variance times the squared length of the traceless part. -/
def halfLength (w : ℂ) : MvPolynomial (Fin n) ℂ :=
  C (w / 2) * ∑ k, X k * tracelessVar n k

variable (w M) in
/-- The closed form of the moments of a power of the pairing, over the factorial. -/
def momentSum (m : ℕ) (Q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ r ∈ range (m / 2 + 1),
    C (r.factorial : ℂ)⁻¹ * halfLength n w ^ r * shiftPart w M (m - 2 * r) Q

/-- A weight variable in the exponential of the pairing is a derivative. -/
theorem coeffwise_pderiv_pairingForm_pow (k : Fin n) (m : ℕ) :
    coeffwise (pderiv k (R := ℂ)).toLinearMap (pairingForm n 1 ^ m) =
      (m : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) * (X k * pairingForm n 1 ^ (m - 1)) := by
  have h1 : coeffwise (pderiv k (R := ℂ)).toLinearMap (pairingForm n 1) = X k := by
    simp only [pairingForm, map_sum, C_mul_X_eq_monomial, coeffwise_monomial,
      Derivation.coeFn_coe, Equiv.Perm.coe_one, id_eq]
    rw [sum_eq_single k (fun i _ hi => by rw [pderiv_X_of_ne hi, map_zero]) (by simp),
      pderiv_X_self]
    rfl
  induction m with
  | zero =>
    refine MvPolynomial.ext _ _ fun e => ?_
    simp [coeff_one, apply_ite (pderiv k (R := ℂ))]
  | succ m ihm =>
    rw [pow_succ, coeffwise_derivation_mul, ihm, h1, Nat.add_sub_cancel]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

/-- Stein's recursion on a power of the pairing. -/
theorem coeffwise_pairingForm_pow_succ (hG : IsWeightGaussian w M) (m : ℕ)
    (Q : MvPolynomial (Fin n) ℂ) :
    coeffwise (Algebra.linearMap ℂ (MvPolynomial (Fin n) ℂ) ∘ₗ M ∘ₗ LinearMap.mulLeft ℂ Q)
        (pairingForm n 1 ^ (m + 1)) =
      C (C w) * ∑ k, MvPolynomial.map C (tracelessVar n k) *
        (coeffwise (Algebra.linearMap ℂ (MvPolynomial (Fin n) ℂ) ∘ₗ M ∘ₗ
            LinearMap.mulLeft ℂ (pderiv k Q)) (pairingForm n 1 ^ m) +
          (m : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) *
            (X k * coeffwise (Algebra.linearMap ℂ (MvPolynomial (Fin n) ℂ) ∘ₗ M ∘ₗ
              LinearMap.mulLeft ℂ Q) (pairingForm n 1 ^ (m - 1)))) := by
  set φ : MvPolynomial (Fin n) ℂ → MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
    fun Q => Algebra.linearMap ℂ (MvPolynomial (Fin n) ℂ) ∘ₗ M ∘ₗ LinearMap.mulLeft ℂ Q
  have hone : ∀ i (p : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)),
      coeffwise (φ Q) (C (X i) * p) = coeffwise (φ (Q * X i)) p := fun i p =>
    MvPolynomial.ext _ _ fun e => by simp [φ]
  have hlin : ∀ i (p : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)), coeffwise (φ (Q * X i)) p =
      ∑ k, C (C (w * ((if i = k then 1 else 0) - (n : ℂ)⁻¹))) *
        (coeffwise (φ (pderiv k Q)) p +
          coeffwise (φ Q) (coeffwise (pderiv k (R := ℂ)).toLinearMap p)) := fun i p =>
    MvPolynomial.ext _ _ fun e => by
      simp only [φ, coeff_coeffwise, coeff_sum, coeff_C_mul, coeff_add, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe, Algebra.linearMap_apply]
      rw [mul_comm Q, mul_assoc, hG, map_mul, map_sum, mul_sum, MvPolynomial.algebraMap_eq]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul C w, map_mul, pderiv_mul, map_add, map_add]
      ring
  have hpf : pairingForm n 1 =
      ∑ i, (C (X i) * X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) := rfl
  rw [pow_succ']
  nth_rw 1 [hpf]
  rw [sum_mul, map_sum, sum_congr rfl fun i _ => by
    rw [mul_assoc, hone, coeffwise_X_mul, hlin, mul_sum]]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hXc : ∀ p, coeffwise (φ Q) ((m : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) * (X k * p)) =
      (m : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℂ)) * (X k * coeffwise (φ Q) p) := fun p => by
    rw [← nsmul_eq_mul, map_nsmul, coeffwise_X_mul, nsmul_eq_mul]
  rw [coeffwise_pderiv_pairingForm_pow, hXc]
  simp only [← mul_assoc (X _)]
  rw [← sum_mul, ← mul_assoc (C (C w))]
  refine congrArg (fun r => r * _) ?_
  simp only [tracelessVar, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, map_sum,
    mul_sub, mul_ite, mul_one, mul_zero, apply_ite C, C_0, sum_sub_distrib, sum_ite_eq',
    mem_univ, if_true]
  rw [← sum_mul]
  ring

/-- The recursion of the closed form. -/
theorem momentSum_succ (m : ℕ) (Q : MvPolynomial (Fin n) ℂ) :
    C w * ∑ k, tracelessVar n k * (C (m.factorial : ℂ) * momentSum w M m (pderiv k Q) +
        C (m : ℂ) * (X k * (C ((m - 1).factorial : ℂ) * momentSum w M (m - 1) Q))) =
      C ((m + 1).factorial : ℂ) * momentSum w M (m + 1) Q := by
  simp only [momentSum]
  set c : ℕ → MvPolynomial (Fin n) ℂ := fun r => C (r.factorial : ℂ)⁻¹ * halfLength n w ^ r
    with hc
  set g : ℕ → MvPolynomial (Fin n) ℂ := fun r => c r * shiftPart w M (m + 1 - 2 * r) Q
  have hfirst : C w * ∑ k, tracelessVar n k * ∑ r ∈ range (m / 2 + 1),
      c r * shiftPart w M (m - 2 * r) (pderiv k Q) =
      ∑ r ∈ range ((m + 1) / 2 + 1), C ((m + 1 - 2 * r : ℕ) : ℂ) * g r := by
    rw [← sum_subset (range_subset_range.2 (show m / 2 + 1 ≤ (m + 1) / 2 + 1 by omega))
      fun r hr hnot => by
        simp only [mem_range, not_lt] at hr hnot
        rw [show m + 1 - 2 * r = 0 by omega, Nat.cast_zero, map_zero, zero_mul]]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have hj : ((m - 2 * r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    simp only [g]
    rw [show m + 1 - 2 * r = m - 2 * r + 1 by omega, shiftPart, mul_left_comm (C _) (c r),
      ← mul_assoc (C ((m - 2 * r + 1 : ℕ) : ℂ)), ← map_mul, mul_div_cancel₀ _ hj, mul_sum,
      mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hstep : ∀ r, C w * (∑ k, tracelessVar n k * X k) * c r =
      C (2 * ((r + 1 : ℕ) : ℂ)) * c (r + 1) := fun r => by
    simp only [hc, halfLength, _root_.pow_succ, Nat.factorial_succ]
    rw [show (∑ k, tracelessVar n k * X k : MvPolynomial (Fin n) ℂ) =
      ∑ k, X k * tracelessVar n k from sum_congr rfl fun k _ => mul_comm _ _]
    have e : (C (2 * ((r + 1 : ℕ) : ℂ)) : MvPolynomial (Fin n) ℂ) *
        C (((r + 1) * r.factorial : ℕ) : ℂ)⁻¹ * C (w / 2) =
        C w * C (r.factorial : ℂ)⁻¹ := by
      rw [← map_mul, ← map_mul, ← map_mul]
      congr 1
      have h1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r.succ_ne_zero
      have h2 := Nat.cast_ne_zero (R := ℂ).2 r.factorial_ne_zero
      rw [Nat.cast_mul]
      field_simp
    linear_combination (-(C (w / 2) * ∑ k, X k * tracelessVar n k) ^ r *
      ∑ k, X k * tracelessVar n k) * e
  have hsecond : C w * ((∑ k, tracelessVar n k * X k) *
      (C (m : ℂ) * C ((m - 1).factorial : ℂ) * ∑ r ∈ range ((m - 1) / 2 + 1),
        c r * shiftPart w M (m - 1 - 2 * r) Q)) =
      C (m.factorial : ℂ) * ∑ r ∈ range ((m + 1) / 2 + 1), C ((2 * r : ℕ) : ℂ) * g r := by
    rcases m with _ | m
    · simp
    rw [Nat.add_sub_cancel, ← map_mul C, ← Nat.cast_mul, ← Nat.factorial_succ]
    rw [show (m + 1 + 1) / 2 = m / 2 + 1 by omega, sum_range_succ' _ (m / 2 + 1)]
    simp only [mul_zero, Nat.cast_zero, map_zero, zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [g]
    rw [show m + 1 + 1 - 2 * (r + 1) = m - 2 * r by omega]
    have h := hstep r
    rw [Nat.cast_mul, Nat.cast_two]
    linear_combination (C ((m + 1).factorial : ℂ) * shiftPart w M (m - 2 * r) Q) * h
  have hsum : (∑ r ∈ range ((m + 1) / 2 + 1), C ((m + 1 - 2 * r : ℕ) : ℂ) * g r) +
      ∑ r ∈ range ((m + 1) / 2 + 1), C ((2 * r : ℕ) : ℂ) * g r =
      C ((m + 1 : ℕ) : ℂ) * ∑ r ∈ range ((m + 1) / 2 + 1), g r := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    rw [← add_mul, ← map_add, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  have hreorg : ∀ (A : Fin n → MvPolynomial (Fin n) ℂ) (B a b d : MvPolynomial (Fin n) ℂ),
      C w * ∑ k, tracelessVar n k * (a * A k + b * (X k * (d * B))) =
        a * (C w * ∑ k, tracelessVar n k * A k) +
          C w * ((∑ k, tracelessVar n k * X k) * (b * d * B)) := fun A B a b d => by
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hreorg, hfirst, hsecond, ← mul_add, hsum, Nat.factorial_succ, Nat.cast_mul, map_mul]
  ring

/-- **The powers of the pairing under a form with Stein's recursion.** -/
theorem coeffwise_pairingForm_pow (hG : IsWeightGaussian w M) (m : ℕ)
    (Q : MvPolynomial (Fin n) ℂ) :
    coeffwise (Algebra.linearMap ℂ (MvPolynomial (Fin n) ℂ) ∘ₗ M ∘ₗ LinearMap.mulLeft ℂ Q)
        (pairingForm n 1 ^ m) =
      C (C (m.factorial : ℂ)) * MvPolynomial.map C (momentSum w M m Q) := by
  induction m using Nat.strong_induction_on generalizing Q with
  | _ m ih =>
    rcases m with _ | m
    · refine MvPolynomial.ext _ _ fun e => ?_
      simp [momentSum, shiftPart, coeff_one, coeff_C, apply_ite M,
        apply_ite (C (σ := Fin n) (R := ℂ))]
    rw [coeffwise_pairingForm_pow_succ hG, ih (m - 1) (by omega),
      sum_congr rfl fun k _ => by rw [ih m (by omega)]]
    have h := congrArg (MvPolynomial.map (C : ℂ →+* MvPolynomial (Fin n) ℂ))
      (momentSum_succ (w := w) (M := M) m Q)
    simp only [map_mul, MvPolynomial.map_C, map_sum, map_add, MvPolynomial.map_X, map_natCast] at h
    simp only [map_natCast]
    exact h

variable {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin n) (Fin n) ℂ)

/-- The invariant polynomial on matrices restricting to half the variance times the squared
length of the traceless part. -/
def matrixHalfLength (n : ℕ) (w : ℂ) : MvPolynomial (Fin n × Fin n) ℂ :=
  C (w / 2) * (Matrix.trace (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ ^ 2) -
    C (n : ℂ)⁻¹ * Matrix.trace (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ ^ 1) ^ 2)

/-- It restricts to the squared length. -/
theorem restrict_matrixHalfLength (w : ℂ) :
    MatrixInvariant.restrict (matrixHalfLength n w) = halfLength n w := by
  rw [matrixHalfLength, halfLength, map_mul, map_sub, map_mul, map_pow, restrict_trace_pow,
    restrict_trace_pow]
  simp only [MatrixInvariant.restrict, aeval_C, MvPolynomial.algebraMap_eq, psum, tracelessVar,
    mul_sub, sum_sub_distrib, pow_one]
  rw [← sum_mul]
  simp only [sq]
  ring

/-- In orthonormal coordinates it is half the variance times the sum of the squares. -/
theorem coordinates_matrixHalfLength [DecidableEq ι]
    (hO : ∀ a b, Matrix.trace (E a * E b) = if a = b then 1 else 0)
    (hE : ∀ a, Matrix.trace (E a) = 0) (w : ℂ) :
    coordinates E (matrixHalfLength n w) = C (w / 2) * ∑ a, X a ^ 2 := by
  have h1 : coordinates E (Matrix.trace (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ ^ 1)) = 0 := by
    simp only [pow_one, Matrix.trace, Matrix.diag_apply, Matrix.mvPolynomialX_apply, coordinates,
      map_sum, aeval_X]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [← sum_mul, ← map_sum, ← map_sum, show ∑ i, E a i i = 0 from hE a, map_zero, map_zero,
      zero_mul]
  have h2 : coordinates E (Matrix.trace (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ ^ 2)) =
      ∑ a, X a ^ 2 := by
    have h : ∀ i j, coordinates E (X (i, j) : MvPolynomial (Fin n × Fin n) ℂ) =
        ∑ a, C (E a i j) * X a := fun i j => by simp [coordinates]
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mvPolynomialX_apply,
      map_sum, map_mul, h, sum_mul_sum]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm, sum_eq_single a]
    · simp only [mul_mul_mul_comm (C _) (X a), ← map_mul, ← sum_mul, ← map_sum]
      rw [show ∑ i, ∑ j, E a i j * E a j i = 1 by
        simpa [Matrix.trace, Matrix.mul_apply] using hO a a, map_one, one_mul]
    · intro b _ hb
      simp only [mul_mul_mul_comm (C _) (X _), ← map_mul, ← sum_mul, ← map_sum]
      rw [show ∑ i, ∑ j, E a i j * E b j i = 0 by
        simpa [Matrix.trace, Matrix.mul_apply, Ne.symm hb] using hO a b, map_zero, zero_mul]
    · simp
  rw [matrixHalfLength, map_mul, map_sub, map_mul, map_pow, h1, h2]
  simp [coordinates]

omit [Fintype ι] in
/-- **The coefficients of the exponential of the sum of squares are the moments.** -/
theorem prod_factorial_mul_coeff_eq_pairing [Fintype ι] (w : ℂ) (e : ι →₀ ℕ) {r : ℕ}
    (hr : e.degree = 2 * r) :
    ((∏ a, (e a).factorial : ℕ) : ℂ) *
        coeff e (C (r.factorial : ℂ)⁻¹ * (C (w / 2) * ∑ a : ι, X a ^ 2) ^ r) =
      pairing (fun _ => w) e := by
  classical
  induction r generalizing e with
  | zero =>
    obtain rfl : e = 0 := Finsupp.degree_eq_zero_iff e |>.1 hr
    simp [pairing]
  | succ r ih =>
    set P : ℕ → MvPolynomial ι ℂ :=
      fun r => C (r.factorial : ℂ)⁻¹ * (C (w / 2) * ∑ a : ι, X a ^ 2) ^ r
    have hstep : ∀ a, pderiv a (P (r + 1)) = C w * X a * P r := fun a => by
      have hd : pderiv a (∑ b : ι, X b ^ 2 : MvPolynomial ι ℂ) = 2 * X a := by
        simp [pderiv_X, Pi.single_apply]
      simp only [P, pderiv_C_mul, pderiv_pow, hd, Nat.add_sub_cancel]
      have hc : C ((r + 1).factorial : ℂ)⁻¹ * ((r + 1 : ℕ) : MvPolynomial ι ℂ) * C (w / 2) * 2 =
          C w * C (r.factorial : ℂ)⁻¹ := by
        rw [← map_natCast (C : ℂ →+* MvPolynomial ι ℂ),
          ← map_ofNat (C : ℂ →+* MvPolynomial ι ℂ) 2, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        have h1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r.succ_ne_zero
        field_simp
      linear_combination (X a * (C (w / 2) * ∑ b : ι, X b ^ 2) ^ r) * hc
    obtain ⟨a, ha⟩ : ∃ a, e a ≠ 0 := by
      by_contra! h
      rw [show e = 0 from Finsupp.ext h, map_zero] at hr
      omega
    obtain ⟨d, rfl⟩ : ∃ d, e = d + Finsupp.single a 1 := ⟨e - Finsupp.single a 1,
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))).symm⟩
    have h := congrArg (coeff d) (hstep a)
    rw [coeff_pderiv, mul_assoc (C w),
      show coeff d (C w * (X a * P r)) = w * coeff d (X a * P r) from coeff_C_mul _ _ _,
      coeff_X_mul'] at h
    rcases eq_or_ne (d a) 0 with hd | hd
    · rw [if_neg (by simp [hd]), mul_zero, hd, Nat.cast_zero, zero_add, mul_one] at h
      change _ * coeff _ (P (r + 1)) = _
      rw [h, mul_zero, pairing_eq_zero (i := a) (by simp [hd])]
    · obtain ⟨u, rfl⟩ : ∃ u, d = u + Finsupp.single a 1 := ⟨d - Finsupp.single a 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hd))).symm⟩
      rw [if_pos (Finsupp.mem_support_iff.2 hd), add_tsub_cancel_right] at h
      simp only [map_add, Finsupp.degree_single] at hr
      have ih' := ih u (by omega)
      rw [add_assoc, ← Finsupp.single_add, pairing_add_two, ← ih']
      rw [add_assoc, ← Finsupp.single_add, Finsupp.add_apply, Finsupp.single_eq_same] at h
      rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a),
        prod_congr rfl fun b hb => by
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hb), add_zero]]
      simp only [P, coeff_C_mul, Finsupp.add_apply, Finsupp.single_eq_same, show (1 : ℕ) + 1 = 2 from rfl,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h ⊢
      linear_combination ((u a : ℂ) + 1) * ((u a).factorial : ℂ) *
        ((∏ b ∈ univ.erase a, (u b).factorial : ℕ) : ℂ) * h

/-- **The expectation of the orbit average of a monomial is its moment.** -/
theorem gaussian_vandermondeProd_mul_orbitPolynomial [DecidableEq ι]
    (hG : IsWeightGaussian w M) (hM : M 1 = 1)
    (hO : ∀ a b, Matrix.trace (E a * E b) = if a = b then 1 else 0)
    (hE : ∀ a, Matrix.trace (E a) = 0) (e : ι →₀ ℕ) :
    M (vandermondeProd n ℂ * orbitPolynomial E (monomial e 1)) =
      (n.factorial : ℂ) * w ^ numPositiveRoots n * pairing (fun _ => w) e := by
  set A := MvPolynomial (Fin n) ℂ
  set φ : A →ₗ[ℂ] A := Algebra.linearMap ℂ A ∘ₗ M ∘ₗ LinearMap.mulLeft ℂ (vandermondeProd n ℂ)
  set k := e.degree
  set N := numPositiveRoots n
  set a : ℂ := (n.factorial : ℂ) * w ^ N
  -- the alternant
  have halt : coeffwise φ (PowerSeries.coeff (k + N) (alternantSeries n)) =
      MvPolynomial.map C (vandermondeProd n ℂ *
        if Even k then C a * (C ((k / 2).factorial : ℂ)⁻¹ * halfLength n w ^ (k / 2)) else 0) := by
    have hperm : ∀ σ : Equiv.Perm (Fin n), coeffwise φ (pairingForm n σ ^ (k + N)) =
        C (C ((Equiv.Perm.sign σ : ℤ) : ℂ)) * coeffwise φ (pairingForm n 1 ^ (k + N)) := fun σ => by
      have hp : pairingForm n σ ^ (k + N) =
          MvPolynomial.map (rename (R := ℂ) σ).toRingHom (pairingForm n 1 ^ (k + N)) := by
        simp [pairingForm]
      rw [hp]
      refine MvPolynomial.ext _ _ fun d => ?_
      rw [coeff_coeffwise, coeff_map, coeff_C_mul, coeff_coeffwise]
      simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.linearMap_apply]
      rw [show vandermondeProd n ℂ = C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          rename σ (vandermondeProd n ℂ) by
        rw [rename_vandermondeProd, ← mul_assoc, ← map_mul, ← Int.cast_mul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, Int.cast_one, map_one, one_mul],
        mul_assoc, ← map_mul, ← smul_eq_C_mul, map_smul, hG.rename_perm hM, smul_eq_mul, map_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, rename_vandermondeProd]
    have hcoef : ∀ σ : Equiv.Perm (Fin n),
        (C (C (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((k + N).factorial : ℂ)⁻¹)) :
          MvPolynomial (Fin n) A) = MvPolynomial.map (algebraMap ℂ A)
            (C (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((k + N).factorial : ℂ)⁻¹)) := fun σ => by
      rw [MvPolynomial.map_C, MvPolynomial.algebraMap_eq]
    rw [coeff_alternantSeries, map_sum, sum_congr rfl fun σ _ => by
      rw [hcoef, coeffwise_map_mul, hperm, ← hcoef, ← mul_assoc, ← map_mul, ← map_mul,
        mul_right_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_mul], sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, coeffwise_pairingForm_pow hG, momentSum]
    have hs : ∑ r ∈ range ((k + N) / 2 + 1),
        C (r.factorial : ℂ)⁻¹ * halfLength n w ^ r *
          shiftPart w M (k + N - 2 * r) (vandermondeProd n ℂ) =
        if Even k then C ((k / 2).factorial : ℂ)⁻¹ * halfLength n w ^ (k / 2) *
          (C (w ^ N) * vandermondeProd n ℂ) else 0 := by
      split_ifs with hk
      · obtain ⟨q, hq⟩ := hk
        rw [sum_eq_single q]
        · rw [shiftPart_vandermondeProd hG hM, if_pos (by omega), show k / 2 = q by omega,
            show k + N - 2 * q = N by omega]
        · intro r hr hne
          rw [mem_range] at hr
          rw [shiftPart_vandermondeProd hG hM, if_neg (by omega), mul_zero]
        · intro h
          rw [mem_range] at h
          omega
      · refine sum_eq_zero fun r hr => ?_
        rw [mem_range] at hr
        rw [shiftPart_vandermondeProd hG hM, if_neg (fun h => hk ⟨r, by omega⟩), mul_zero]
    rw [hs]
    have hf := Nat.cast_ne_zero (R := ℂ).2 (k + N).factorial_ne_zero
    split_ifs
    · rw [← mul_assoc (C (C _)), ← map_mul, ← map_mul, inv_mul_cancel₀ hf, map_one, map_one,
        one_mul]
      simp only [a, map_mul, MvPolynomial.map_C, map_natCast]
      ring
    · simp
  -- the kernel
  have hker : coeffwise φ (orbitKernel n k) = MvPolynomial.map C
      (if Even k then C a * (C ((k / 2).factorial : ℂ)⁻¹ * matrixHalfLength n w ^ (k / 2))
        else 0) := by
    have hinv : (if Even k then C a * (C ((k / 2).factorial : ℂ)⁻¹ *
        matrixHalfLength n w ^ (k / 2)) else 0 : MvPolynomial (Fin n × Fin n) ℂ) ∈
        invariants (Fin n) ℂ := by
      split_ifs
      · refine mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Subalgebra.algebraMap_mem _ _)
          (pow_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (trace_pow_mem_invariants 2)
            (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (trace_pow_mem_invariants 1) 2)))) _))
      · exact zero_mem _
    refine sub_eq_zero.1 (eq_zero_of_restrict_eq_zero (sub_mem
      (coeffwise_mem_invariants n φ (extend_mem_invariants _))
      (map_mem_invariants C hinv)) ?_)
    rw [map_sub, restrict_coeffwise, orbitKernel, restrict_extend, restrict_map, sub_eq_zero]
    refine mul_left_cancel₀ (vandermondeProd_ne_zero (n := n) (K := A)) ?_
    have h := congrArg (PowerSeries.coeff (k + N)) (orbitFactor_mul_seriesOperator n φ)
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul, coeff_seriesOperator,
      coeff_seriesOperator, halt] at h
    rw [h, map_mul, show MvPolynomial.map C (vandermondeProd n ℂ) = vandermondeProd n A by
      simp [A, vandermondeProd]]
    split_ifs
    · rw [map_mul (MatrixInvariant.restrict), map_mul (MatrixInvariant.restrict), map_pow,
        restrict_matrixHalfLength]
      simp [MatrixInvariant.restrict]
    · simp
  have h := congrArg (coeff 0)
    (map_kernelPolynomial_monomial E φ (orbitKernel n) e 1)
  rw [show φ (kernelPolynomial E (orbitKernel n) (monomial e 1)) =
      C (M (vandermondeProd n ℂ * orbitPolynomial E (monomial e 1))) from rfl, coeff_C, if_pos rfl,
    one_mul, hker] at h
  rw [h]
  have hcm : ∀ q : MvPolynomial (Fin n × Fin n) ℂ,
      coordinates E (MvPolynomial.map (C : ℂ →+* A) q) =
        MvPolynomial.map C (coordinates E q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C r => simp [coordinates]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p c hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      simp [coordinates]
  rw [hcm, coeff_map, ← map_mul C, coeff_C, if_pos rfl]
  by_cases hk : Even k
  · obtain ⟨q, hq⟩ := hk
    rw [if_pos ⟨q, hq⟩, map_mul (coordinates E), map_mul (coordinates E), map_pow (coordinates E),
      coordinates_matrixHalfLength E hO hE,
      show k / 2 = q by omega]
    have hC : ∀ c : ℂ, coordinates E (C c : MvPolynomial (Fin n × Fin n) ℂ) = C c := fun c =>
      aeval_C _ _
    rw [hC, hC, coeff_C_mul, mul_left_comm,
      prod_factorial_mul_coeff_eq_pairing w e (show e.degree = 2 * q by omega)]
  · obtain ⟨b, hb⟩ : ∃ b, ¬ Even (e b) := by
      by_contra! hall
      exact hk (by
        simp only [k, Finsupp.degree_eq_sum]
        exact even_sum _ fun i _ => hall i)
    rw [if_neg hk, map_zero, coeff_zero, mul_zero, pairing_eq_zero hb, mul_zero]

variable {S : Type*} [Fintype S] [DecidableEq S] [DecidableEq ι]

/-- **The expectation of the Weyl denominator times the orbit averages.** -/
theorem expectation_weylDenominator_mul_orbitColours
    (hO : ∀ a b, Matrix.trace (E a * E b) = if a = b then 1 else 0)
    (hE : ∀ a, Matrix.trace (E a) = 0) (w : S → ℂ) (f : MvPolynomial (S × ι) ℂ) :
    FormalGauss.expectation (fun p : S × Fin (n - 1) =>
          w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : ℂ))
        (weylDenominator ℂ S n * orbitColours E S f) =
      (n.factorial : ℂ) ^ Fintype.card S * (∏ x, w x ^ numPositiveRoots n) *
        FormalGauss.expectation (fun p : S × ι => w p.1) f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial e r =>
    rw [orbitColours_monomial, mul_smul_comm, map_smul, weylDenominator, ← prod_mul_distrib,
      prod_congr rfl fun x _ => (map_mul (cartanPullback x) _ _).symm,
      expectation_prod_cartanPullback, expectation_monomial, smul_eq_mul]
    have h : ∀ x, FormalGauss.expectation (fun p : S × Fin (n - 1) =>
          w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : ℂ))
        (cartanPullback x (vandermondeProd n ℂ *
          orbitPolynomial E (monomial (colourPart e x) 1))) =
        (n.factorial : ℂ) * w x ^ numPositiveRoots n *
          pairing (fun _ => w x) (colourPart e x) := fun x =>
      gaussian_vandermondeProd_mul_orbitPolynomial E (isWeightGaussian_expectation (n := n) w x)
        (by simp [expectation_one]) hO hE (colourPart e x)
    rw [prod_congr rfl fun x _ => h x, prod_mul_distrib, prod_mul_distrib, prod_const, card_univ]
    simp only [pairing, Fintype.prod_prod_type, colourPart,
      Finsupp.equivFunOnFinite_symm_apply_apply]
    ring

/-- **The moments of the orbit averages are Wick pairings.** -/
theorem sum_pairing_mul_coeff_orbitColours
    (hO : ∀ a b, Matrix.trace (E a * E b) = if a = b then 1 else 0)
    (hE : ∀ a, Matrix.trace (E a) = 0) (w : S → ℂ) (f : MvPolynomial (S × ι) ℂ) :
    ∑ e ∈ (weylDenominator ℂ S n * orbitColours E S f).support,
        pairing (fun p : S × Fin (n - 1) =>
          w p.1 / ((((p.2 : ℕ) + 1) * ((p.2 : ℕ) + 2) : ℕ) : ℂ)) e *
          (weylDenominator ℂ S n * orbitColours E S f).coeff e =
      (n.factorial : ℂ) ^ Fintype.card S * (∏ x, w x ^ numPositiveRoots n) *
        wickPairing (fun a b : S × ι => if a = b then -w a.1 else 0) f := by
  rw [← expectation_eq_sum, expectation_weylDenominator_mul_orbitColours E hO hE]
  congr 1
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial e r =>
    rw [expectation_monomial, SlTwoTrace.pairing_eq_prod_gaussMoment,
      show (fun a b : S × ι => if a = b then -w a.1 else 0) =
        fun a b => Matrix.diagonal (fun p : S × ι => -w p.1) a b from
        funext fun a => funext fun b => (Matrix.diagonal_apply (fun p : S × ι => -w p.1) a b).symm,
      SlTwoTrace.wickPairing_diagonal_monomial]
    simp

end SlTrace

end
