/-
Quadratic tensors from their values on the covectors of Plücker.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Quadratic tensors from their values on Plücker covectors

At the point `z` the covectors `z i • dz j - z j • dz i` span those that vanish on `z`.  Polynomials
`P i j k l` with the relations of the values of a symmetric tensor on the pairs of these covectors
are such values, of exactly one symmetric tensor without divergence.

## Main definitions and results

* `FurtherTheory.Faithful.koszulTensor`: the tensor.
* `FurtherTheory.Faithful.eq_koszulTensor`: it has the values `P`.
-/

open MvPolynomial

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ}

theorem pderiv_pderiv_comm (i j : Fin m) (P : MvPolynomial (Fin m) ℂ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  ext e
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, add_right_comm e]
  by_cases h : i = j
  · subst h
    ring
  · simp [h, Ne.symm h]
    ring

/-- The divergence of the multiples of a variable. -/
theorem sum_pderiv_X_mul (i : Fin m) (p : Fin m → MvPolynomial (Fin m) ℂ) :
    ∑ a, pderiv a (X i * p a) = p i + X i * ∑ a, pderiv a (p a) := by
  simp only [pderiv_mul, pderiv_X, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp

/-- The divergence of the multiples of the radial field. -/
theorem sum_pderiv_X_self_mul {p : MvPolynomial (Fin m) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∑ a, pderiv a (X a * p) = (m + d : ℂ) • p := by
  simp only [pderiv_mul, pderiv_X_self, one_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hp.sum_X_mul_pderiv, add_smul, Nat.cast_smul_eq_nsmul]

/-- **Exactness of the Koszul complex**, with the homotopy. -/
theorem koszul_exact {P : Fin m → Fin m → MvPolynomial (Fin m) ℂ} {d : ℕ}
    (hP : ∀ i j, (P i j).IsHomogeneous d) (hs : ∀ i j, P j i = -P i j)
    (h : ∀ a i j, X a * P i j + X i * P j a + X j * P a i = 0) (i j : Fin m) :
    (m + d - 2 : ℂ) • P i j = X i * ∑ a, pderiv a (P a j) - X j * ∑ a, pderiv a (P a i) := by
  have h3 : ∑ a, pderiv a (X a * P i j + X i * P j a + X j * P a i) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [h, map_zero]
  simp only [map_add, Finset.sum_add_distrib] at h3
  rw [sum_pderiv_X_self_mul (hP i j), sum_pderiv_X_mul, sum_pderiv_X_mul] at h3
  have h4 : ∑ a, pderiv a (P j a) = -∑ a, pderiv a (P a j) := by
    simp only [hs _ j, map_neg, Finset.sum_neg_distrib]
  rw [h4, hs i j] at h3
  rw [← sub_eq_zero, ← h3, sub_smul, two_smul]
  ring

/-- The symmetric tensor without divergence whose values on the covectors `z i • dz j - z j • dz i`
are the polynomials `P`. -/
def koszulTensor (P : Fin m → Fin m → Fin m → Fin m → MvPolynomial (Fin m) ℂ) (j l : Fin m) :
    MvPolynomial (Fin m) ℂ :=
  ((m + 2 : ℂ) * (m + 1))⁻¹ • ∑ k, ∑ i, pderiv k (pderiv i (P i j k l))

variable {P : Fin m → Fin m → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

theorem isHomogeneous_koszulTensor (hP : ∀ i j k l, (P i j k l).IsHomogeneous 4) (j l : Fin m) :
    (koszulTensor P j l).IsHomogeneous 2 :=
  Submodule.smul_mem (homogeneousSubmodule (Fin m) ℂ 2) _
    (IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ => (hP _ _ _ _).pderiv.pderiv)

theorem koszulTensor_symm (h2 : ∀ i j k l, P k l i j = P i j k l) (j l : Fin m) :
    koszulTensor P j l = koszulTensor P l j := by
  rw [koszulTensor, koszulTensor, Finset.sum_comm]
  simp only [h2 _ j _ l, pderiv_pderiv_comm]

theorem divergence_koszulTensor (h1 : ∀ i j k l, P i j l k = -P i j k l) (j : Fin m) :
    ∑ l, pderiv l (koszulTensor P j l) = 0 := by
  have h : ∑ l, ∑ k, ∑ i, pderiv l (pderiv k (pderiv i (P i j k l))) =
      -∑ l, ∑ k, ∑ i, pderiv l (pderiv k (pderiv i (P i j k l))) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← map_neg, ← h1]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => pderiv_pderiv_comm _ _ _
  simp only [koszulTensor, Derivation.map_smul, map_sum, ← Finset.smul_sum, self_eq_neg.1 h,
    smul_zero]

/-- **Uniqueness**: a symmetric tensor without divergence is determined by its values. -/
theorem koszulTensor_eq {q : Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    (hq : ∀ a b, (q a b).IsHomogeneous 2) (hs : ∀ a b, q a b = q b a)
    (hd : ∀ b, ∑ a, pderiv a (q a b) = 0)
    (hP : ∀ i j k l, P i j k l =
      X i * X k * q j l - X i * X l * q j k - X j * X k * q i l + X j * X l * q i k) (j l : Fin m) :
    koszulTensor P j l = q j l := by
  have hd' : ∀ b, ∑ a, pderiv a (q b a) = 0 := fun b => by simp only [hs b, hd]
  have h1 : ∀ k, ∑ i, pderiv i (P i j k l) = (m + 2 : ℂ) • (X k * q j l - X l * q j k) := fun k => by
    have h2 : ∀ i, P i j k l = X i * (X k * q j l - X l * q j k) -
        X j * (X k * q i l - X l * q i k) := fun i => by
      rw [hP]
      ring
    simp only [h2, map_sub, Finset.sum_sub_distrib]
    rw [sum_pderiv_X_self_mul (d := 3) (((isHomogeneous_X ℂ k).mul (hq j l)).sub
      ((isHomogeneous_X ℂ l).mul (hq j k))), sum_pderiv_X_mul]
    simp only [map_sub, Finset.sum_sub_distrib]
    rw [sum_pderiv_X_mul, sum_pderiv_X_mul, hd, hd, hs l k,
      show (m + (3 : ℕ) : ℂ) = (m + 2) + 1 by push_cast; ring, add_smul, one_smul]
    ring
  have hc : (m + 2 : ℂ) * (m + 1) ≠ 0 := by norm_cast
  rw [koszulTensor, inv_smul_eq_iff₀ hc]
  simp only [← map_sum, h1, Derivation.map_smul, ← Finset.smul_sum, map_sub,
    Finset.sum_sub_distrib]
  rw [sum_pderiv_X_self_mul (hq j l), sum_pderiv_X_mul, hd', mul_zero, add_zero, mul_smul,
    show (m + (2 : ℕ) : ℂ) = (m + 1) + 1 by push_cast; ring, add_smul _ (1 : ℂ), one_smul,
    add_sub_cancel_right]

section Exact

variable (hP : ∀ i j k l, (P i j k l).IsHomogeneous 4) (h1 : ∀ i j k l, P j i k l = -P i j k l)
  (h2 : ∀ i j k l, P k l i j = P i j k l)
  (h3 : ∀ a i j k l, X a * P i j k l + X i * P j a k l + X j * P a i k l = 0)

include h1 h2 h3

/-- The identity of Bianchi. -/
theorem koszul_bianchi (j b k l : Fin m) : P b j k l + P k j l b + P l j b k = 0 := by
  refine (mul_eq_zero.1 (?_ : X b * (P b j k l + P k j l b + P l j b k) = 0)).resolve_left
    (X_ne_zero b)
  have e1 := h3 b k j l b
  have e2 := h3 b l j b k
  have e3 := h3 b k l j b
  rw [h2 j b, h2 j b, h2 j b] at e3
  linear_combination e1 + e2 - e3 + X b * h1 b j k l - X j * (h2 l b b k + h1 b l b k)

include hP

/-- **A tensor with the values `P`.** -/
theorem eq_koszulTensor (i j k l : Fin m) :
    P i j k l = X i * X k * koszulTensor P j l - X i * X l * koszulTensor P j k -
      X j * X k * koszulTensor P i l + X j * X l * koszulTensor P i k := by
  have h1' : ∀ i j k l, P i j l k = -P i j k l := fun i j k l => by rw [← h2, h1, h2]
  let u : Fin m → Fin m → Fin m → MvPolynomial (Fin m) ℂ := fun j k l => ∑ a, pderiv a (P a j k l)
  have e1 : ∀ i j k l, (m + 2 : ℂ) • P i j k l = X i * u j k l - X j * u i k l := fun i j k l => by
    have := koszul_exact (P := fun i j => P i j k l) (fun i j => hP i j k l) (fun i j => h1 i j k l)
      (fun a i j => h3 a i j k l) i j
    rw [← this]
    congr 1
    norm_num
    ring
  have e2 : ∀ j k l, (m + 1 : ℂ) • u j k l = X k * ∑ b, pderiv b (u j b l) -
      X l * ∑ b, pderiv b (u j b k) := fun j k l => by
    have := koszul_exact (P := u j) (d := 3) (fun k l => IsHomogeneous.sum _ _ _ fun a _ =>
      (hP a j k l).pderiv) (fun k l => ?_) (fun b k l => ?_) k l
    · rw [← this]
      congr 1
      norm_num
      ring
    · simp only [u, h1' _ _ k l, map_neg, Finset.sum_neg_distrib]
    · have e : ∑ a, pderiv a (X b * P a j k l + X k * P a j l b + X l * P a j b k) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have := h3 b k l a j
          rw [h2 a j k l, h2 a j l b, h2 a j b k] at this
          rw [this, map_zero]
      simp only [map_add, Finset.sum_add_distrib, sum_pderiv_X_mul] at e
      linear_combination e - koszul_bianchi h1 h2 h3 j b k l
  have e3 : ∀ j l, koszulTensor P j l = ((m + 2 : ℂ) * (m + 1))⁻¹ • ∑ b, pderiv b (u j b l) :=
    fun j l => by simp only [koszulTensor, u, map_sum]
  have hc : (m + 2 : ℂ) * (m + 1) ≠ 0 := by norm_cast
  refine smul_right_injective _ hc ?_
  have e4 : ((m + 2 : ℂ) * (m + 1)) • P i j k l =
      X i * ((m + 1 : ℂ) • u j k l) - X j * ((m + 1 : ℂ) • u i k l) := by
    rw [mul_comm, mul_smul, e1, smul_sub, mul_smul_comm, mul_smul_comm]
  simp only [e3, mul_smul_comm, ← smul_sub, ← smul_add]
  rw [smul_inv_smul₀ hc, e4, e2, e2]
  ring

end Exact

end FurtherTheory.Faithful
