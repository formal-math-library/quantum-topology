import Canon.Lemmas.Links2.SymmetricFunction.Omega
import Canon.Published2.SymmetricFunction.OneSub
import Canon.SymmetricFunction.PowerSum
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The plethystic substitution of `(1 - q) X` on power sums

The substitution multiplies the power sum `p_k` by `1 - q^k`. This comes from the logarithmic
derivative of the series of the complete functions, which Newton's identities express by the power
sums: the substitution divides this series by its value at `q`.
-/

noncomputable section

open Finset PowerSeries

namespace Published2.SymmetricFunction

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A complete function of positive degree is a variable. -/
private theorem complete_succ (k : ℕ) :
    SymmetricFunction.complete R ((k + 1 : ℕ) : ℤ) = MvPolynomial.X k := by
  rw [SymmetricFunction.complete, if_neg (by lia), if_neg (by lia)]
  congr 1

/-- Newton's identity `n h_n = ∑ p_i h_j`, the sum over `i + j = n`. -/
theorem sum_powerSum_mul_complete (n : ℕ) :
    ∑ x ∈ antidiagonal n, SymmetricFunction.powerSum R x.1 *
      SymmetricFunction.complete R (x.2 : ℕ) = n * SymmetricFunction.complete R (n : ℕ) := by
  rcases n with _ | n
  · simp [SymmetricFunction.powerSum]
  rw [Nat.sum_antidiagonal_succ, SymmetricFunction.powerSum, zero_mul, zero_add,
    Nat.sum_antidiagonal_eq_sum_range_succ fun i j => SymmetricFunction.powerSum R (i + 1) *
      SymmetricFunction.complete R (j : ℕ), sum_range_succ, Nat.sub_self,
    SymmetricFunction.powerSum,
    ← Fin.sum_univ_eq_sum_range fun i => SymmetricFunction.powerSum R (i + 1) *
      SymmetricFunction.complete R ((n - i : ℕ) : ℕ)]
  have h : ∀ i : Fin n, SymmetricFunction.complete R ((n - (i : ℕ) : ℕ) : ℕ) =
      SymmetricFunction.complete R ((n : ℤ) - (i : ℕ)) := fun i => by rw [Nat.cast_sub i.2.le]
  simp only [h]
  simp [SymmetricFunction.complete]

/-- Newton's identities as an equation between series: `t H' = P H` for the images of the complete
functions and of the power sums. -/
private theorem X_mul_derivative_complete (φ : MvPolynomial ℕ R →+* S) :
    X * d⁄dX S (mk fun n => φ (SymmetricFunction.complete R (n : ℕ))) =
      mk (fun n => φ (SymmetricFunction.powerSum R n)) *
        mk fun n => φ (SymmetricFunction.complete R (n : ℕ)) := by
  ext n
  rcases n with _ | n
  · simp [SymmetricFunction.powerSum]
  have h := congrArg φ (sum_powerSum_mul_complete (R := R) (n + 1))
  rw [map_sum, map_mul, map_natCast] at h
  rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, mul_comm, ← Nat.cast_succ, ← h, coeff_mul]
  exact sum_congr rfl fun x _ => by rw [map_mul, coeff_mk, coeff_mk]

variable [Algebra (MvPolynomial ℕ R) S]

/-- The image of a complete function. -/
theorem oneSub_complete (q : S) (k : ℕ) :
    oneSub R q (SymmetricFunction.complete R (k : ℕ)) =
      ∑ x ∈ antidiagonal k, (-q) ^ x.1 * algebraMap (MvPolynomial ℕ R) S
        (elementary R x.1 * SymmetricFunction.complete R (x.2 : ℕ)) := by
  rcases k with _ | k
  · simp [SymmetricFunction.complete]
  · rw [complete_succ, oneSub, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j => (-q) ^ i * algebraMap (MvPolynomial ℕ R) S
        (elementary R i * SymmetricFunction.complete R (j : ℕ))]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (by simpa [Nat.lt_succ_iff] using hj)]
    simp

/-- The plethystic substitution of `(1 - q) X` multiplies the power sum `p_k` by `1 - q^k`. -/
theorem oneSub_powerSum (q : S) (k : ℕ) : oneSub R q (SymmetricFunction.powerSum R k) =
    (1 - q ^ k) * algebraMap (MvPolynomial ℕ R) S (SymmetricFunction.powerSum R k) := by
  have hN := X_mul_derivative_complete (algebraMap (MvPolynomial ℕ R) S)
  have hQ := X_mul_derivative_complete (oneSub R q)
  set a := algebraMap (MvPolynomial ℕ R) S
  set H : S⟦X⟧ := mk fun n => a (SymmetricFunction.complete R (n : ℕ)) with hH
  set E : S⟦X⟧ := mk fun n => (-1) ^ n * a (elementary R n) with hE
  set P : S⟦X⟧ := mk fun n => a (SymmetricFunction.powerSum R n) with hP
  set G : S⟦X⟧ := mk fun n => oneSub R q (SymmetricFunction.complete R (n : ℕ)) with hG
  set Q : S⟦X⟧ := mk fun n => oneSub R q (SymmetricFunction.powerSum R n)
  have hEH : E * H = 1 := by
    ext n
    have h := congrArg a (sum_elementary_mul_complete R n)
    rw [map_sum, apply_ite a, map_one, map_zero] at h
    rw [coeff_mul, coeff_one, ← h]
    exact sum_congr rfl fun x _ => by simp [hE, hH]
  have hGH : G * rescale q H = H := by
    have h : G = rescale q E * H := by
      ext n
      rw [coeff_mk, coeff_mul, oneSub_complete]
      refine sum_congr rfl fun x _ => ?_
      rw [coeff_rescale, coeff_mk, coeff_mk, map_mul, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [h, mul_right_comm, ← map_mul, hEH, map_one, one_mul]
  have hNq : X * d⁄dX S (rescale q H) = rescale q P * rescale q H := by
    rw [← map_mul, ← hN]
    ext n
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_rescale, coeff_rescale, coeff_succ_X_mul,
        coeff_derivative, mul_assoc]
  have hD : P * H = (Q + rescale q P) * H := by
    rw [← hN]
    conv_lhs => rw [← hGH, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination G * hNq + rescale q H * hQ + (Q + rescale q P) * hGH
  have h := congrArg (coeff k) (show P = Q + rescale q P by
    linear_combination E * hD + (Q + rescale q P - P) * hEH)
  rw [map_add, coeff_rescale, coeff_mk, coeff_mk] at h
  linear_combination -h

omit [CommRing S] [Algebra (MvPolynomial ℕ R) S]

/-- The coefficients of the extension to power series. -/
theorem coeff_oneSubSeries (F : (MvPolynomial ℕ R)⟦X⟧) (n : ℕ) : coeff n (oneSubSeries R F) =
    ∑ p ∈ antidiagonal n, coeff p.2 (oneSub R (X : (MvPolynomial ℕ R)⟦X⟧) (coeff p.1 F)) :=
  coeff_mk n fun n => ∑ p ∈ antidiagonal n,
    coeff p.2 (oneSub R (X : (MvPolynomial ℕ R)⟦X⟧) (coeff p.1 F))

/-- On a constant series the extension is the substitution for the variable `q`. -/
theorem oneSubSeries_C (f : MvPolynomial ℕ R) : oneSubSeries R (C f) = oneSub R X f := by
  ext1 n
  rw [coeff_oneSubSeries, sum_eq_single (0, n)]
  · simp
  · rintro ⟨a, b⟩ h h'
    rw [coeff_C, if_neg, map_zero, map_zero]
    rintro rfl
    exact h' (by simpa using h)
  · simp

variable (R) in
/-- The extension fixes the variable `q`. -/
theorem oneSubSeries_X : oneSubSeries R X = X := by
  ext1 n
  rw [coeff_oneSubSeries]
  rcases n with _ | n
  · simp [coeff_X]
  rw [sum_eq_single (1, n)]
  · simp [coeff_X, coeff_one]
  · rintro ⟨a, b⟩ h h'
    rw [coeff_X, if_neg, map_zero, map_zero]
    rintro rfl
    exact h' (by simpa [add_comm 1] using h)
  · simp [add_comm 1]

/-- A homomorphism that extends the substitution and fixes the variable `q` is the extension. -/
theorem eq_oneSubSeries {ψ : (MvPolynomial ℕ R)⟦X⟧ →+* (MvPolynomial ℕ R)⟦X⟧}
    (hC : ∀ f, ψ (C f) = oneSub R X f) (hX : ψ X = X) : ψ = oneSubSeries R := by
  have h : ∀ n (F : (MvPolynomial ℕ R)⟦X⟧), X ^ n ∣ ψ F - oneSubSeries R F := by
    intro n
    induction n with
    | zero => exact fun F => by simp
    | succ n ih =>
      intro F
      obtain ⟨G, hG⟩ := X_dvd_iff.2 (show constantCoeff (F - C (constantCoeff F)) = 0 by simp)
      have hF : F = C (constantCoeff F) + X * G := by rw [← hG]; ring
      rw [hF, map_add, map_add, map_mul, map_mul, hC, hX, oneSubSeries_C, oneSubSeries_X,
        add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (ih G)
  refine RingHom.ext fun F => PowerSeries.ext fun n => ?_
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.1 (h (n + 1) F) n n.lt_succ_self

end Published2.SymmetricFunction

end
