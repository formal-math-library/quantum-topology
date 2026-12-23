/-
First order operators on the homogeneous polynomials of one degree.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Homogeneous
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# First order operators on homogeneous polynomials

An operator on the homogeneous polynomials of one degree in at least two variables that
differentiates them, at every point of a dense set, along a vector, differentiates them along a
linear vector field.

## Main result

* `FurtherTheory.Faithful.exists_linearField`
-/

open MvPolynomial

noncomputable section

namespace FurtherTheory.Faithful

/-- Polynomials that agree off the zeros of another one are equal. -/
theorem eq_of_eval_eq {σ : Type*} {P P' R : MvPolynomial σ ℂ} (hR : R ≠ 0)
    (h : ∀ z, eval z R ≠ 0 → eval z P = eval z P') : P = P' := by
  refine mul_left_cancel₀ hR (MvPolynomial.funext fun z => ?_)
  by_cases hz : eval z R = 0
  · simp [hz]
  · simp [h z hz]

/-- A factor of a homogeneous polynomial, the other being a power of a variable, is homogeneous. -/
theorem isHomogeneous_of_X_pow_mul {σ : Type*} {i : σ} {P : MvPolynomial σ ℂ} {k l : ℕ}
    (h : (X i ^ l * P).IsHomogeneous (l + k)) : P.IsHomogeneous k := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    refine ih (isHomogeneous_of_X_mul (i := i) ?_)
    rw [← mul_assoc, ← pow_succ']
    convert! h using 1
    ring

variable {m : ℕ}

/-- The derivative of a power of a linear form along a vector. -/
theorem sum_pderiv_toMvPolynomial_pow (N : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) (k : ℕ)
    (z w : Fin m → ℂ) :
    ∑ i, eval z (pderiv i (N.toMvPolynomial j ^ k)) * w i =
      k * (N.mulVec z) j ^ (k - 1) * (N.mulVec w) j := by
  have h1 : ∀ i, eval z (pderiv i (N.toMvPolynomial j)) = N j i :=
    fun i => by
      simp only [Matrix.toMvPolynomial, map_sum, pderiv_monomial, Finsupp.single_apply]
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
      simp
  have h2 : ∀ i, eval z (pderiv i (N.toMvPolynomial j ^ k)) =
      k * (N.mulVec z) j ^ (k - 1) * N j i := fun i => by
    rw [Derivation.leibniz_pow]
    simp [h1, Matrix.toMvPolynomial_eval_eq_apply, mul_assoc]
  simp only [h2, mul_assoc, ← Finset.mul_sum]
  rfl

/-- **First order operators are linear vector fields.** -/
theorem exists_linearField {k : ℕ} (hk : 0 < k) (hm : 1 < m)
    {T : MvPolynomial (Fin m) ℂ → MvPolynomial (Fin m) ℂ}
    (hT : ∀ P, P.IsHomogeneous k → (T P).IsHomogeneous k) {R : MvPolynomial (Fin m) ℂ} (hR : R ≠ 0)
    (h : ∀ z, eval z R ≠ 0 → ∃ w : Fin m → ℂ, ∀ P, P.IsHomogeneous k →
      eval z (T P) = ∑ i, eval z (pderiv i P) * w i) :
    ∃ B : Matrix (Fin m) (Fin m) ℂ, ∀ P, P.IsHomogeneous k → ∀ z,
      eval z (T P) = ∑ i, eval z (pderiv i P) * (B.mulVec z) i := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  -- the field in the direction of one variable
  have hL : ∀ j : Fin m, ∃ L : MvPolynomial (Fin m) ℂ, L.IsHomogeneous 1 ∧ ∀ z, ∀ w : Fin m → ℂ,
      eval z R ≠ 0 → z j ≠ 0 → (∀ P, P.IsHomogeneous (l + 1) →
        eval z (T P) = ∑ i, eval z (pderiv i P) * w i) → (l + 1) * w j = eval z L := by
    intro j
    obtain ⟨i, hij⟩ := exists_ne j
    have h1 : (X j ^ (l + 1) : MvPolynomial (Fin m) ℂ).IsHomogeneous (l + 1) :=
      isHomogeneous_X_pow j _
    have h2 : (X i ^ (l + 1) : MvPolynomial (Fin m) ℂ).IsHomogeneous (l + 1) :=
      isHomogeneous_X_pow i _
    have h3 : (X i ^ l * X j : MvPolynomial (Fin m) ℂ).IsHomogeneous (l + 1) :=
      (isHomogeneous_X_pow i l).mul (isHomogeneous_X ℂ j)
    have hpow : ∀ (j : Fin m) (z w : Fin m → ℂ),
        ∑ i, eval z (pderiv i (X j ^ (l + 1) : MvPolynomial (Fin m) ℂ)) * w i =
          (l + 1) * z j ^ l * w j := fun j z w => by
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [pderiv_X_of_ne hi.symm])
        (by simp)]
      simp
    have key : T (X j ^ (l + 1)) * X i ^ (l + 1) =
        X j ^ l * (C (l + 1 : ℂ) * X i * T (X i ^ l * X j) -
          C (l : ℂ) * X j * T (X i ^ (l + 1))) := by
      refine eq_of_eval_eq hR fun z hz => ?_
      obtain ⟨w, hw⟩ := h z hz
      have e1 := hw _ h1
      have e2 := hw _ h2
      have e3 := hw _ h3
      rw [hpow] at e1 e2
      rw [Finset.sum_eq_add i j hij (fun a _ ha => by
        simp [pderiv_X_of_ne ha.1.symm, pderiv_X_of_ne ha.2.symm]) (by simp)
        (by simp)] at e3
      simp [pderiv_X_of_ne hij, pderiv_X_of_ne hij.symm] at e3
      have e4 : (l : ℂ) * z i ^ (l - 1) * z i = l * z i ^ l := by
        cases l with
        | zero => simp
        | succ l => rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
      simp only [map_mul, map_sub, map_pow, eval_X, eval_C, e1, e2, e3]
      linear_combination -(z j ^ l * (l + 1) * z j * w i) * e4
    obtain ⟨L, hL⟩ : X j ^ l ∣ T (X j ^ (l + 1)) := X_prime.pow_dvd_of_dvd_mul_right l
      (fun h0 => hij.symm (X_dvd_X.1 (X_prime.dvd_of_dvd_pow h0))) ⟨_, key⟩
    refine ⟨L, isHomogeneous_of_X_pow_mul (i := j) (hL ▸ hT _ h1), fun z w hz hzj hw => ?_⟩
    have e1 := hw _ h1
    rw [hpow, hL, map_mul, map_pow, eval_X] at e1
    refine mul_left_cancel₀ (pow_ne_zero l hzj) ?_
    rw [e1]
    ring
  choose L hL hLw using hL
  choose b hb using fun j => exists_eq_sum_of_isHomogeneous_one (hL j)
  have hl : (l + 1 : ℂ) ≠ 0 := by exact_mod_cast l.succ_ne_zero
  refine ⟨Matrix.of fun j i => (l + 1 : ℂ)⁻¹ * b j i, fun P hP z => ?_⟩
  have hprod : ∏ j, (X j : MvPolynomial (Fin m) ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => X_ne_zero j
  have e : T P = ∑ i, pderiv i P * (C (l + 1 : ℂ)⁻¹ * L i) :=
    eq_of_eval_eq (mul_ne_zero hR hprod) fun z hz => by
      rw [map_mul] at hz
      obtain ⟨w, hw⟩ := h z (left_ne_zero_of_mul hz)
      have hzj : ∀ j, z j ≠ 0 := fun j hj => right_ne_zero_of_mul hz (by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [eval_X, hj]))
      rw [hw P hP, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, eval_C, ← hLw j z w (left_ne_zero_of_mul hz) (hzj j) hw,
        inv_mul_cancel_left₀ hl]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, eval_C, hb, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc]

end FurtherTheory.Faithful

end
