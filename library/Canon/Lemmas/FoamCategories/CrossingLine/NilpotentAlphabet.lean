/-
Alphabets whose power sum is critical are nilpotent.
-/
import Canon.Lemmas.FoamCategories.Comparison.PowerSumDerivative
import Canon.Lemmas.FoamCategories.Comparison.UnionAlphabet
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Critical alphabets

In the elementary functions of an alphabet, with generating series `E`, Newton's identities say
that the series of `± p_{n+1}` is `E'/E`, so its derivative by `e_{j+1}` is the derivative of
`z^{j+1}/E`.  Where all derivatives of `p_{N+1}` vanish the coefficients of `1/E` up to `N` form
a vanishing window as long as the alphabet, so `1/E` is a polynomial and the alphabet is
nilpotent.  So are two alphabets whose union is.

* `FoamCat.isNilpotent_of_telescopingQuotient_eq_zero`: **a critical alphabet is nilpotent.**
* `FoamCat.isNilpotent_of_unionAlphabet`: alphabets with a nilpotent union.
-/

noncomputable section

namespace FoamCat

open MvPolynomial

variable {k : Type*} [CommRing k] {r : ℕ}

/-- A derivation on the coefficients of a product of series. -/
theorem mk_pderiv_mul {σ : Type*} (i : σ) (f g : PowerSeries (MvPolynomial σ k)) :
    PowerSeries.mk (fun m => pderiv i (PowerSeries.coeff m (f * g))) =
      PowerSeries.mk (fun m => pderiv i (PowerSeries.coeff m f)) * g +
        f * PowerSeries.mk (fun m => pderiv i (PowerSeries.coeff m g)) := by
  ext1 m
  simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, map_sum, pderiv_mul,
    Finset.sum_add_distrib]

variable (k r) in
/-- Newton's identities for series: the alternating power sums times the alphabet give the
derivative of the alphabet. -/
theorem alphabetPoly_mul_powerSums :
    (alphabetPoly (X : Fin r → MvPolynomial (Fin r) k) : PowerSeries (MvPolynomial (Fin r) k)) *
        PowerSeries.mk (fun m => (-1) ^ m * powerSumInElementary k r m) =
      PowerSeries.derivative (MvPolynomial (Fin r) k)
        (alphabetPoly (X : Fin r → MvPolynomial (Fin r) k) :
          PowerSeries (MvPolynomial (Fin r) k)) := by
  ext1 m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, coeff_zero_alphabetPoly, one_mul,
    Nat.sub_zero, coeff_succ_alphabetPoly]
  rw [powerSumInElementary_newton k r m, mul_add, Finset.mul_sum, ← add_assoc]
  have h₁ : ∀ l : Fin r, (-1 : MvPolynomial (Fin r) k) ^ m * (if (l : ℕ) < m then
      (-1) ^ (l : ℕ) * X l * powerSumInElementary k r (m - 1 - l) else 0) =
      -(if (l : ℕ) < m then
        X l * ((-1) ^ (m - (l + 1)) * powerSumInElementary k r (m - (l + 1))) else 0) := by
    intro l
    split_ifs with hl
    · obtain ⟨q, rfl⟩ : ∃ q, m = q + ((l : ℕ) + 1) := ⟨m - (l + 1), by omega⟩
      rw [show q + ((l : ℕ) + 1) - 1 - l = q by omega, Nat.add_sub_cancel, pow_add, pow_succ]
      have h2 : (-1 : MvPolynomial (Fin r) k) ^ (l : ℕ) * (-1) ^ (l : ℕ) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      linear_combination (-(X l * (-1) ^ q * powerSumInElementary k r q)) * h2
    · rw [mul_zero, neg_zero]
  have h₂ : ∑ l ∈ Finset.range m, (if h : l < r then (X ⟨l, h⟩ : MvPolynomial (Fin r) k) else 0) *
      ((-1) ^ (m - (l + 1)) * powerSumInElementary k r (m - (l + 1))) =
      ∑ l : Fin r, if (l : ℕ) < m then
        X l * ((-1) ^ (m - (l + 1)) * powerSumInElementary k r (m - (l + 1))) else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij_ne_zero (fun l _ _ => (⟨l.1, l.isLt⟩ : Fin r).1) (fun l hl _ => ?_)
      (fun a _ _ b _ _ h => Fin.ext h) (fun l hl hne => ?_) fun l hl _ => ?_).symm
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hl).2
    · by_cases h : l < r
      · exact ⟨⟨l, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hl⟩,
          by simpa [h] using hne, rfl⟩
      · simp [h] at hne
    · simp
  simp only [h₁, h₂, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [add_sub_cancel_left, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  push_cast
  ring

variable (k r) in
/-- The derivatives of the power sums. -/
theorem coeff_pderiv_powerSums (j : Fin r) (m : ℕ)
    {F : PowerSeries (MvPolynomial (Fin r) k)}
    (hF : (alphabetPoly (X : Fin r → MvPolynomial (Fin r) k) :
      PowerSeries (MvPolynomial (Fin r) k)) * F = 1) :
    pderiv j ((-1) ^ m * powerSumInElementary k r m) =
      PowerSeries.coeff (m + 1) (PowerSeries.X ^ ((j : ℕ) + 1) * F) *
        ((m : MvPolynomial (Fin r) k) + 1) := by
  classical
  set E : PowerSeries (MvPolynomial (Fin r) k) :=
    (alphabetPoly (X : Fin r → MvPolynomial (Fin r) k) : PowerSeries (MvPolynomial (Fin r) k))
  set Q := PowerSeries.mk (fun m => (-1) ^ m * powerSumInElementary k r m)
  set D := PowerSeries.derivative (MvPolynomial (Fin r) k)
  have hEQ : E * Q = D E := alphabetPoly_mul_powerSums k r
  have hDE : PowerSeries.mk (fun m => pderiv j (PowerSeries.coeff m E)) =
      PowerSeries.X ^ ((j : ℕ) + 1) := by
    ext1 l
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, Polynomial.coeff_coe]
    rcases l with _ | l
    · simp [coeff_zero_alphabetPoly]
    · rw [coeff_succ_alphabetPoly]
      split_ifs with h₁ h₂ h₂
      · simp [show (⟨l, h₁⟩ : Fin r) = j from Fin.ext (by simpa using h₂)]
      · rw [pderiv_X, Pi.single_eq_of_ne]
        exact fun e => h₂ (by rw [← e])
      · exact absurd j.isLt (by omega)
      · exact map_zero _
  have hDD : PowerSeries.mk (fun l => pderiv j (PowerSeries.coeff l (D E))) =
      D (PowerSeries.X ^ ((j : ℕ) + 1)) := by
    ext1 l
    rw [← hDE, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      PowerSeries.coeff_mk, pderiv_mul]
    simp
  have key : PowerSeries.mk (fun l => pderiv j (PowerSeries.coeff l Q)) =
      D (PowerSeries.X ^ ((j : ℕ) + 1) * F) := by
    have h := mk_pderiv_mul j E Q
    rw [hEQ, hDD, hDE] at h
    have hF' : F * E = 1 := mul_comm E F ▸ hF
    calc _ = F * E * PowerSeries.mk (fun l => pderiv j (PowerSeries.coeff l Q)) := by
          rw [hF', one_mul]
      _ = F * (D (PowerSeries.X ^ ((j : ℕ) + 1)) - PowerSeries.X ^ ((j : ℕ) + 1) * Q) := by
          rw [h, add_sub_cancel_left, mul_assoc]
      _ = D (PowerSeries.X ^ ((j : ℕ) + 1) * F) := by
          have hone : D (E * F) = 0 := by rw [hF]; exact Derivation.map_one_eq_zero D
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hone
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← hEQ] at *
          linear_combination (-(PowerSeries.X ^ ((j : ℕ) + 1)) * F) * hone +
            (PowerSeries.X ^ ((j : ℕ) + 1) * (Q * F + D F)) * hF'
  have := congrArg (PowerSeries.coeff m) key
  rwa [PowerSeries.coeff_mk, PowerSeries.coeff_derivative, PowerSeries.coeff_mk] at this

variable {T : Type*} [CommRing T] [Algebra k T] {N : ℕ}

/-- **An alphabet where all derivatives of the power sum `p_{N+1}` vanish is nilpotent.** -/
theorem isNilpotent_of_telescopingQuotient_eq_zero (hN : IsUnit ((N + 1 : ℕ) : k))
    (x : Fin r → T)
    (h : ∀ j, telescopingQuotient k (powerSumInElementary k r N) x x j = 0) (i : Fin r) :
    IsNilpotent (x i) := by
  set E := alphabetPoly (X : Fin r → MvPolynomial (Fin r) k)
  set F := PowerSeries.invOfUnit (E : PowerSeries (MvPolynomial (Fin r) k)) 1
  have hF : (E : PowerSeries (MvPolynomial (Fin r) k)) * F = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp [E, coeff_zero_alphabetPoly])
  set ψ : MvPolynomial (Fin r) k →+* T := (aeval x).toRingHom
  set G := PowerSeries.map ψ F
  have hEG : (alphabetPoly x : PowerSeries T) * G = 1 := by
    rw [show (alphabetPoly x : PowerSeries T) =
        PowerSeries.map ψ (E : PowerSeries (MvPolynomial (Fin r) k)) by
      rw [← Polynomial.polynomial_map_coe, map_alphabetPoly]
      congr 2
      funext l
      simp [ψ], ← map_mul, hF, map_one]
  -- the window of vanishing coefficients
  have hwin : ∀ j : Fin r, (j : ℕ) ≤ N → PowerSeries.coeff (N - j) G = 0 := fun j hj => by
    have e := congrArg (aeval x) (coeff_pderiv_powerSums k r j N hF)
    rw [pderiv_mul, show pderiv j ((-1 : MvPolynomial (Fin r) k) ^ N) = 0 by simp, zero_mul,
      zero_add, map_mul, ← telescopingQuotient_self, h j, mul_zero,
      show N + 1 = N - j + ((j : ℕ) + 1) by omega, PowerSeries.coeff_X_pow_mul, map_mul] at e
    refine (IsUnit.mul_left_eq_zero ((hN.map (algebraMap k T)))).1 ?_
    rw [e, PowerSeries.coeff_map]
    simp [ψ]
  have hzero : ∀ m, m ≤ N → N < m + r → PowerSeries.coeff m G = 0 := fun m hm hr => by
    simpa [show N - (N - m) = m by omega] using hwin ⟨N - m, by omega⟩ (Nat.sub_le _ _)
  have hall : ∀ m, N < m + r → PowerSeries.coeff m G = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hr
      rcases le_or_gt m N with hm | hm
      · exact hzero m hm hr
      · have e := congrArg (PowerSeries.coeff m) hEG
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          PowerSeries.coeff_one, if_neg (by omega), Finset.sum_eq_single 0] at e
        · simpa [coeff_zero_alphabetPoly] using e
        · intro l hl hl0
          obtain ⟨l, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by omega⟩
          rw [Polynomial.coeff_coe, coeff_succ_alphabetPoly]
          simp only [Finset.mem_range] at hl
          split_ifs with hlr
          · rw [ih _ (by omega) (by omega), mul_zero]
          · rw [zero_mul]
        · simp
  -- the inverse is a polynomial
  have hpoly : (PowerSeries.trunc (N + 1) G : PowerSeries T) = G := by
    ext1 m
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rfl
    · exact (hall m (by have := i.isLt; omega)).symm
  have hunit : IsUnit (alphabetPoly x) := IsUnit.of_mul_eq_one (PowerSeries.trunc (N + 1) G)
    (Polynomial.coe_injective T (by rw [Polynomial.coe_mul, hpoly, hEG, Polynomial.coe_one]))
  have e := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1 hunit).2 ((i : ℕ) + 1) (by simp)
  rwa [coeff_succ_alphabetPoly, dif_pos i.isLt] at e

/-- Two alphabets with a nilpotent union are nilpotent. -/
theorem isNilpotent_of_unionAlphabet {A : Type*} [CommRing A] {a c n : ℕ} (hn : n = a + c)
    (u : Fin a → A) (w : Fin c → A) (h : ∀ j, IsNilpotent (unionAlphabet n u w j)) :
    (∀ i, IsNilpotent (u i)) ∧ ∀ i, IsNilpotent (w i) := by
  have hunit : IsUnit (alphabetPoly u * alphabetPoly w) := by
    refine Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.2 ⟨?_, fun l hl => ?_⟩
    · simp [Polynomial.mul_coeff_zero, coeff_zero_alphabetPoly]
    · obtain ⟨l, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by omega⟩
      by_cases hl' : l < n
      · exact h ⟨l, hl'⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
        · exact IsNilpotent.zero
        · have := natDegree_alphabetPoly_le u
          have := natDegree_alphabetPoly_le w
          have := Polynomial.natDegree_mul_le (p := alphabetPoly u) (q := alphabetPoly w)
          omega
  have key : ∀ {q : ℕ} (v : Fin q → A), IsUnit (alphabetPoly v) → ∀ i, IsNilpotent (v i) :=
    fun {q} v hv i => by
      have e := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1 hv).2 ((i : ℕ) + 1) (by simp)
      rwa [coeff_succ_alphabetPoly, dif_pos i.isLt] at e
  exact ⟨key u (isUnit_of_mul_isUnit_left hunit), key w (isUnit_of_mul_isUnit_right hunit)⟩

end FoamCat

end
