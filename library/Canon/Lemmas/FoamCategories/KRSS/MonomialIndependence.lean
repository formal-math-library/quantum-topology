import Canon.Lemmas.FoamCategories.KRSS.Positivity
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The monomials of refined invariants are independent

The Laurent monomials in `a`, `q` and `t` are linearly independent in `ℚ(a, q, t)`, so the
coefficients of a Poincaré polynomial of coloured homology are the dimensions of the homology.

## Main results

* `FoamCat.eq_zero_of_sum_smul_monomial_eq_zero`.
* `FoamCat.finsum_colouredMonomial_ne_sum`: a nonzero tridegree shows in the Poincaré polynomial.
-/

noncomputable section

namespace FoamCat

open KnotsQuivers

/-- The Laurent monomial `a ^ A q ^ Q t ^ T` of the exponents `(A, Q, T)`. -/
def laurentMonomial (x : ℤ × ℤ × ℤ) : AQTField :=
  AQTField.a ^ x.1 * AQTField.q ^ x.2.1 * AQTField.t ^ x.2.2

/-- The exponents of a Laurent monomial times the `N`-th power of `a q t`. -/
def shiftedExponent (N : ℕ) (x : ℤ × ℤ × ℤ) : (Fin 2 →₀ ℕ) × ℕ :=
  (Finsupp.single 0 (x.1 + N).toNat + Finsupp.single 1 (x.2.1 + N).toNat, (x.2.2 + N).toNat)

/-- A Laurent monomial times a high power of `a q t` is a monomial. -/
theorem laurentMonomial_mul_pow {N : ℕ} {x : ℤ × ℤ × ℤ} (h₁ : -(N : ℤ) ≤ x.1)
    (h₂ : -(N : ℤ) ≤ x.2.1) (h₃ : -(N : ℤ) ≤ x.2.2) :
    laurentMonomial x * polyToAQT aqtPoly ^ N = polyToAQT (Polynomial.monomial
      (shiftedExponent N x).2 (MvPolynomial.monomial (shiftedExponent N x).1 (1 : ℚ))) := by
  obtain ⟨ha, hq, ht⟩ := aqt_ne_zero
  obtain ⟨va, vq, vt⟩ := polyToAQT_vars
  have hp : ∀ {y : AQTField}, y ≠ 0 → ∀ E : ℤ, -(N : ℤ) ≤ E →
      y ^ E * y ^ N = y ^ (E + (N : ℤ)).toNat := fun {y} hy E hE => by
    rw [← zpow_natCast y N, ← zpow_add₀ hy, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hm : (Polynomial.monomial (shiftedExponent N x).2
        (MvPolynomial.monomial (shiftedExponent N x).1 (1 : ℚ))) =
      Polynomial.C (MvPolynomial.X 0) ^ (x.1 + N).toNat *
        Polynomial.C (MvPolynomial.X 1) ^ (x.2.1 + N).toNat *
          Polynomial.X ^ (x.2.2 + N).toNat := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ← Polynomial.C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul]
    rfl
  rw [hm, map_mul, map_mul, map_pow, map_pow, map_pow, va, vq, vt, ← hp ha _ h₁, ← hp hq _ h₂,
    ← hp ht _ h₃, laurentMonomial,
    show polyToAQT aqtPoly = AQTField.a * AQTField.q * AQTField.t by
      rw [aqtPoly, map_mul, Polynomial.C_mul, map_mul, va, vq, vt]]
  ring

/-- The exponents of a monomial determine those of the Laurent monomial. -/
theorem shiftedExponent_inj {N : ℕ} {x y : ℤ × ℤ × ℤ}
    (hx : -(N : ℤ) ≤ x.1 ∧ -(N : ℤ) ≤ x.2.1 ∧ -(N : ℤ) ≤ x.2.2)
    (hy : -(N : ℤ) ≤ y.1 ∧ -(N : ℤ) ≤ y.2.1 ∧ -(N : ℤ) ≤ y.2.2)
    (h : shiftedExponent N x = shiftedExponent N y) : x = y := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  have ha : (x.1 + N).toNat = (y.1 + N).toNat := by
    simpa [shiftedExponent] using DFunLike.congr_fun h1 0
  have hq : (x.2.1 + N).toNat = (y.2.1 + N).toNat := by
    simpa [shiftedExponent] using DFunLike.congr_fun h1 1
  have ht : (x.2.2 + N).toNat = (y.2.2 + N).toNat := h2
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- The Laurent monomials are linearly independent over the integers. -/
theorem eq_zero_of_sum_smul_monomial_eq_zero {s : Finset (ℤ × ℤ × ℤ)} {c : ℤ × ℤ × ℤ → ℤ}
    (h : ∑ x ∈ s, c x • laurentMonomial x = 0) {x₀ : ℤ × ℤ × ℤ} (hx₀ : x₀ ∈ s) : c x₀ = 0 := by
  classical
  set N := s.sup fun x => x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs
  have hN : ∀ x ∈ s, -(N : ℤ) ≤ x.1 ∧ -(N : ℤ) ≤ x.2.1 ∧ -(N : ℤ) ≤ x.2.2 := fun x hx => by
    have := Finset.le_sup (f := fun x : ℤ × ℤ × ℤ => x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs) hx
    omega
  have h1 : polyToAQT (∑ x ∈ s, c x • Polynomial.monomial (shiftedExponent N x).2
      (MvPolynomial.monomial (shiftedExponent N x).1 (1 : ℚ))) = polyToAQT 0 := by
    rw [map_zero, map_sum, ← zero_mul (polyToAQT aqtPoly ^ N), ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_zsmul, smul_mul_assoc,
      laurentMonomial_mul_pow (hN x hx).1 (hN x hx).2.1 (hN x hx).2.2]
  have h2 := congrArg (MvPolynomial.coeff (shiftedExponent N x₀).1)
    (congrArg (fun p => Polynomial.coeff p (shiftedExponent N x₀).2) (polyToAQT_injective h1))
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, MvPolynomial.coeff_zero,
    MvPolynomial.coeff_sum, Finset.sum_eq_single x₀ ?_ (fun h0 => absurd hx₀ h0)] at h2
  · rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_monomial, if_pos rfl] at h2
    simpa using h2
  · intro x hx hne
    simp only [Polynomial.coeff_smul, Polynomial.coeff_monomial]
    split_ifs with hT
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg, smul_zero]
      exact fun hAQ => hne (shiftedExponent_inj (hN x hx) (hN x₀ hx₀) (Prod.ext hAQ hT))
    · simp

/-- The exponents of the monomial of a tridegree. -/
def colouredExponent (n : ℕ) (e : ℤ) (r : ℕ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((r : ℤ) * (n - 1) - r * e - 2 * x.2.1,
    -(x.1 + 2 * x.2.1 + r * (n - 1) + r * (r - 1) * (e + 1)),
    x.1 + x.2.1 + x.2.2 + r * ((n : ℤ) - 1 - e))

/-- Different tridegrees have different exponents. -/
theorem injective_colouredExponent (n : ℕ) (e : ℤ) (r : ℕ) :
    Function.Injective (colouredExponent n e r) := by
  intro x y h
  simp only [colouredExponent, Prod.mk.injEq] at h
  exact Prod.ext (by linarith [h.1, h.2.1])
    (Prod.ext (by linarith [h.1]) (by linarith [h.1, h.2.1, h.2.2]))

/-- A sum of coloured monomials in which a tridegree occurs differs from every combination of
Laurent monomials in which its monomial does not occur. -/
theorem finsum_colouredMonomial_ne_sum (n : ℕ) (e : ℤ) (r : ℕ) {c : ℤ × ℤ × ℤ → ℕ}
    (hc : {x | c x ≠ 0}.Finite) {x₀ : ℤ × ℤ × ℤ} (hx₀ : c x₀ ≠ 0) {s : Finset (ℤ × ℤ × ℤ)}
    (hs : colouredExponent n e r x₀ ∉ s) (d : ℤ × ℤ × ℤ → ℤ) :
    (∑ᶠ x, c x • colouredMonomial n e r x.1 x.2.1 x.2.2) ≠
      ∑ y ∈ s, d y • laurentMonomial y := by
  classical
  intro h
  rw [finsum_eq_sum_of_support_subset (s := hc.toFinset) _ fun x hx => hc.mem_toFinset.mpr
    fun h0 => hx (by simp [h0])] at h
  let E := hc.toFinset.image (colouredExponent n e r)
  let f : ℤ × ℤ × ℤ → ℤ := fun y =>
    (if y ∈ E then (c (Function.invFun (colouredExponent n e r) y) : ℤ) else 0) -
      (if y ∈ s then d y else 0)
  have h0 : ∑ y ∈ E ∪ s, f y • laurentMonomial y = 0 := by
    simp only [f, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_eq_right.mpr Finset.subset_union_right, sub_eq_zero,
      Finset.sum_image fun x _ y _ hxy => injective_colouredExponent n e r hxy, ← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Function.leftInverse_invFun (injective_colouredExponent n e r) x, natCast_zsmul]
    rfl
  have hE : colouredExponent n e r x₀ ∈ E :=
    Finset.mem_image_of_mem _ (hc.mem_toFinset.mpr hx₀)
  have := eq_zero_of_sum_smul_monomial_eq_zero h0 (Finset.mem_union_left _ hE)
  simp only [f, if_pos hE, if_neg hs, sub_zero, Nat.cast_eq_zero,
    Function.leftInverse_invFun (injective_colouredExponent n e r) x₀] at this
  exact hx₀ this

end FoamCat
