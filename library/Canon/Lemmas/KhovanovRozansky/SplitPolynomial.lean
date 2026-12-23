import Canon.KhovanovRozansky.Saddle
import Canon.Lemmas.KhovanovRozansky.ForgetChains
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The polynomials in the saddle map with one variable for each circle

When a saddle splits a circle in two, erasing the marks leaves one variable on each circle.  The
sum of the two sums of monomials in the saddle map is then a multiple of a geometric sum, so its
products modulo the `n`-th powers are read off on the diagonal.

## Main results

* `KhovanovRozansky.splitPoly_eq`: the sum in the saddle map on two circles.
* `KhovanovRozansky.coeff_splitPoly_mul_eq`: its products read off on the diagonal.
-/

noncomputable section

namespace KhovanovRozansky

open MatrixFactorization MvPolynomial

variable (n : ℕ)

/-- The two marks of each circle equal. -/
def pairUp : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval ![X 0, X 0, X 1, X 1]

/-- All four marks equal. -/
def oneUp : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ := aeval fun _ => Polynomial.X

/-- The sum of the two sums of monomials in `η` where each circle has one variable. -/
def splitPoly : MvPolynomial (Fin 2) ℚ :=
  pairUp (saddlePoly n (X 0) (X 1) (X 2) + saddlePoly n (X 1) (X 2) (X 3))

/-- Times the difference of the variables it is a multiple of that of their powers. -/
theorem splitPoly_mul :
    (X 1 - X 0) * splitPoly n = C (((n : ℚ) + 1) / 2) * (X 1 ^ n - X 0 ^ n) := by
  have e : ∀ x y z, pairUp (saddlePoly n x y z) =
      C (1 / 2) * tripleGeomSum n (pairUp x) (pairUp y) (pairUp z) := fun x y z => by
    simp [saddlePoly, tripleGeomSum, map_sum]
  have h1 := sub_mul_tripleGeomSum_right n (X 0 : MvPolynomial (Fin 2) ℚ) (X 1) (X 0)
  have h2 := sub_mul_tripleGeomSum_left n (X 1 : MvPolynomial (Fin 2) ℚ) (X 0) (X 1)
  rw [← tripleGeomSum_swap_right] at h1
  rw [← tripleGeomSum_swap_left] at h2
  have hp : pairUp (X 0) = X 0 ∧ pairUp (X 1) = X 0 ∧ pairUp (X 2) = X 1 ∧ pairUp (X 3) = X 1 := by
    simp [pairUp]
  rw [splitPoly, map_add, e, e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  rw [arcPoly_diagonal] at h1 h2
  have hC : C (((n : ℚ) + 1) / 2) = C (1 / 2) * ((n + 1 : ℕ) : MvPolynomial (Fin 2) ℚ) := by
    rw [← map_natCast C, ← map_mul]; push_cast; ring_nf
  rw [hC]
  linear_combination C (1 / 2) * h1 + C (1 / 2) * h2

/-- The sum in `η` where each circle has one variable, written out. -/
theorem splitPoly_eq : splitPoly n = C (((n : ℚ) + 1) / 2) *
    ∑ i ∈ Finset.range n, X 1 ^ i * X 0 ^ (n - 1 - i) := by
  have hne : (X 1 - X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    sub_ne_zero.2 fun e => absurd (X_injective e) (by decide)
  refine mul_left_cancel₀ hne ?_
  rw [splitPoly_mul, ← Commute.geom_sum₂_mul (Commute.all _ _) n]
  ring

/-- A polynomial differs from what it is with both variables equal by a multiple of their
difference. -/
theorem sub_dvd_sub_diagonal (p : MvPolynomial (Fin 2) ℚ) :
    (X 1 - X 0) ∣ p - Polynomial.aeval (X (0 : Fin 2)) (oneUp p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [oneUp, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, show oneUp (X i) = Polynomial.X from aeval_X _ _, Polynomial.aeval_X]
    rw [show p * X i - Polynomial.aeval (X (0 : Fin 2)) (oneUp p) * X 0 =
      (p - Polynomial.aeval (X (0 : Fin 2)) (oneUp p)) * X i +
        Polynomial.aeval (X (0 : Fin 2)) (oneUp p) * (X i - X 0) by ring]
    refine dvd_add (hp.mul_right _) (Dvd.dvd.mul_left ?_ _)
    fin_cases i <;> simp

/-- If with both variables equal no power below `n` is left, then times the sum in `η` no
monomial with both exponents below `n` is left. -/
theorem coeff_splitPoly_mul (w : MvPolynomial (Fin 2) ℚ)
    (hw : ∀ k < n, (oneUp w).coeff k = 0) (d : Fin 2 →₀ ℕ) (hd : ∀ i, d i < n) :
    (splitPoly n * w).coeff d = 0 := by
  obtain ⟨R, hR⟩ := Polynomial.X_pow_dvd_iff.2 hw
  obtain ⟨H, hH⟩ := sub_dvd_sub_diagonal w
  have e : splitPoly n * w = X 0 ^ n *
      (splitPoly n * Polynomial.aeval (X (0 : Fin 2)) R - C (((n : ℚ) + 1) / 2) * H) +
      X 1 ^ n * (C (((n : ℚ) + 1) / 2) * H) := by
    rw [hR, map_mul, map_pow, Polynomial.aeval_X] at hH
    linear_combination splitPoly n * hH + H * splitPoly_mul n
  have h0 : ∀ (i : Fin 2) q, (X i ^ n * q : MvPolynomial (Fin 2) ℚ).coeff d = 0 := fun i q => by
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro h
    have := h i
    rw [Finsupp.single_eq_same] at this
    exact absurd (hd i) (Nat.not_lt.2 this)
  rw [e, coeff_add, h0, h0, add_zero]

/-- Times the sum in `η`, the coefficient of a monomial with both exponents below `n` is that of
one power with both variables equal. -/
theorem coeff_splitPoly_mul_eq (w : MvPolynomial (Fin 2) ℚ) (k : ℕ) (d : Fin 2 →₀ ℕ)
    (hd : ∀ i, d i < n) (hk : d 0 + d 1 = n - 1 + k) :
    (splitPoly n * (2 * w)).coeff d = ((n : ℚ) + 1) * (oneUp w).coeff k := by
  classical
  obtain ⟨H, hH⟩ := sub_dvd_sub_diagonal w
  have h0 : ∀ (i : Fin 2) q, (X i ^ n * q : MvPolynomial (Fin 2) ℚ).coeff d = 0 := fun i q => by
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro h
    have := h i
    rw [Finsupp.single_eq_same] at this
    exact absurd (hd i) (Nat.not_lt.2 this)
  set S : MvPolynomial (Fin 2) ℚ := ∑ i ∈ Finset.range n, X 1 ^ i * X 0 ^ (n - 1 - i) with hS
  have hS' : (X 1 - X 0) * S = X 1 ^ n - X 0 ^ n := by
    rw [hS, ← Commute.geom_sum₂_mul (Commute.all _ _) n]
    ring
  have e : splitPoly n * (2 * w) = C ((n : ℚ) + 1) *
      (S * Polynomial.aeval (X (0 : Fin 2)) (oneUp w)) +
        (X 1 ^ n * (C ((n : ℚ) + 1) * H) - X 0 ^ n * (C ((n : ℚ) + 1) * H)) := by
    have h2 : (2 : MvPolynomial (Fin 2) ℚ) * C (((n : ℚ) + 1) / 2) = C ((n : ℚ) + 1) := by
      rw [← map_ofNat C, ← map_mul]
      congr 1
      ring
    rw [splitPoly_eq, ← hS]
    linear_combination S * w * h2 + C ((n : ℚ) + 1) * S * hH + C ((n : ℚ) + 1) * H * hS'
  rw [e, coeff_add, coeff_sub, h0, h0, sub_zero, add_zero, coeff_C_mul]
  congr 1
  have hmon : ∀ i m : ℕ, i < n →
      (X 1 ^ i * X 0 ^ (n - 1 - i) * X 0 ^ m : MvPolynomial (Fin 2) ℚ).coeff d =
        if i = d 1 ∧ m = k then 1 else 0 := fun i m hi => by
    rw [mul_assoc, ← pow_add, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul,
      coeff_monomial]
    refine if_congr ⟨fun h => ?_, fun h => Finsupp.ext fun l => ?_⟩ rfl rfl
    · have h₀ := DFunLike.congr_fun h 0
      have h₁ := DFunLike.congr_fun h 1
      simp at h₀ h₁
      have := hd 0
      omega
    · have := hd 0
      have := hd 1
      fin_cases l <;> simp <;> omega
  generalize oneUp w = P
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, mul_add, coeff_add, hP, hQ, Polynomial.coeff_add]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, mul_left_comm, coeff_C_mul, hS,
      Finset.sum_mul, coeff_sum, Polynomial.coeff_monomial]
    rw [Finset.sum_congr rfl fun i hi => hmon i m (Finset.mem_range.1 hi)]
    by_cases hm : m = k
    · subst hm
      simp [Finset.sum_ite_eq', Finset.mem_range, hd 1]
    · simp [hm]

/-- Polynomials in two variables split off their constant term. -/
theorem exists_eq_C_add (p : MvPolynomial (Fin 2) ℚ) :
    ∃ g h, p = C (constantCoeff p) + X 0 * g + X 1 * h := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, h, e⟩ := hp
    obtain ⟨g', h', e'⟩ := hq
    exact ⟨g + g', h + h', by rw [map_add, map_add]; linear_combination e + e'⟩
  | mul_X p i _ =>
    fin_cases i
    · exact ⟨p, 0, by simp; ring⟩
    · exact ⟨0, p, by simp; ring⟩

/-- A polynomial in two variables is its value on the diagonal plus a multiple of their
difference. -/
theorem exists_eq_diagonal_add (p : MvPolynomial (Fin 2) ℚ) :
    ∃ r, p = aeval (fun _ : Fin 2 => (X 1 : MvPolynomial (Fin 2) ℚ)) p + (X 0 - X 1) * r := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, e⟩ := hp
    obtain ⟨g', e'⟩ := hq
    exact ⟨g + g', by rw [map_add]; linear_combination e + e'⟩
  | mul_X p i hp =>
    obtain ⟨r, e⟩ := hp
    rw [map_mul, aeval_X]
    generalize aeval (fun _ : Fin 2 => (X 1 : MvPolynomial (Fin 2) ℚ)) p = d at e ⊢
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact ⟨X 0 * r + d, by rw [e]; ring⟩
    · exact ⟨X 1 * r, by rw [e]; ring⟩

/-- Half the sums of monomials in `η` are homogeneous. -/
theorem isHomogeneous_saddlePoly (i j k : Fin 4) :
    (saddlePoly n (X i) (X j) (X k)).IsHomogeneous (n - 1) := by
  refine IsHomogeneous.C_mul (IsHomogeneous.sum _ _ _ fun a ha =>
      IsHomogeneous.sum _ _ _ fun b hb => ?_) _
  have h : a + b + (n - 1 - a - b) = n - 1 := by
    simp only [Finset.mem_range] at ha hb
    omega
  have hm := ((isHomogeneous_X_pow (R := ℚ) i a).mul (isHomogeneous_X_pow (R := ℚ) j b)).mul
    (isHomogeneous_X_pow (R := ℚ) k (n - 1 - a - b))
  rwa [h] at hm

/-- The polynomials allowed as `r` in `η` are zero for `n < 2` and homogeneous of degree `n - 2`
otherwise. -/
theorem isHomogeneous_parameter {n : ℕ} {r : MvPolynomial (Fin 4) ℚ}
    (hr : HasDegree r (2 * (n : ℤ) - 4)) : (n < 2 → r = 0) ∧ r.IsHomogeneous (n - 2) := by
  have key : ∀ d ∈ r.support, 2 * (d.degree : ℤ) = 2 * (n : ℤ) - 4 := fun d hd => by
    have h := hr (mem_support_iff.1 hd)
    rw [← h, Finsupp.degree_apply]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_comm]
  refine ⟨fun hn => MvPolynomial.ext _ _ fun d => ?_, fun d hd => ?_⟩
  · by_contra hd
    have := key d (mem_support_iff.2 (by simpa using hd))
    omega
  · have := key d (mem_support_iff.2 hd)
    rw [show Finsupp.weight (1 : Fin 4 → ℕ) d = d.degree from
      (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).symm]
    omega

end KhovanovRozansky

end
