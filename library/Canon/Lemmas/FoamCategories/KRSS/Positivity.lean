import Canon.KnotsQuivers.ColouredHomology
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Positivity of the coloured Poincaré polynomials

The Poincaré polynomials of coloured homology are sums of monomials with natural coefficients:
after multiplication by a power of `a q t` they are polynomials with a nonnegative value at
`a = q = t = 1`. So, for example, none of them is `-1`.

## Main results

* `FoamCat.finsum_colouredMonomial_ne_neg_one`.
* `FoamCat.not_isReducedSymmetricSuperpolynomial_neg_one`.
-/

noncomputable section

namespace FoamCat

open KnotsQuivers Homfly
open scoped Manifold

/-- The inclusion of the polynomials in `a`, `q` and `t` into `ℚ(a, q, t)`. -/
def polyToAQT : Polynomial (MvPolynomial (Fin 2) ℚ) →+* AQTField :=
  (algebraMap (Polynomial AQField) AQTField).comp
    (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin 2) ℚ) AQField))

/-- The inclusion of the polynomials is injective. -/
theorem polyToAQT_injective : Function.Injective polyToAQT :=
  (RatFunc.algebraMap_injective AQField).comp
    (Polynomial.map_injective _ (IsFractionRing.injective _ _))

/-- The value of a polynomial at `a = q = t = 1`. -/
def valueAtOnes : Polynomial (MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  Polynomial.eval₂RingHom (MvPolynomial.eval fun _ => 1) 1

/-- The product `a q t` as a polynomial. -/
def aqtPoly : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1) * Polynomial.X

/-- The variables of the field are the images of the variables. -/
theorem polyToAQT_vars :
    polyToAQT (Polynomial.C (MvPolynomial.X 0)) = AQTField.a ∧
      polyToAQT (Polynomial.C (MvPolynomial.X 1)) = AQTField.q ∧
        polyToAQT Polynomial.X = AQTField.t := by
  simp [polyToAQT, AQTField.a, AQTField.q, AQTField.t, AQTField.ofAQ, AQField.a, AQField.q,
    AQField.var]

/-- The variables do not vanish. -/
theorem aqt_ne_zero : AQTField.a ≠ 0 ∧ AQTField.q ≠ 0 ∧ AQTField.t ≠ 0 := by
  refine ⟨?_, ?_, RatFunc.X_ne_zero⟩ <;> simp [AQTField.a, AQTField.q, AQTField.ofAQ]

/-- The elements that become, times a power of `a q t`, polynomials with a nonnegative value at
`a = q = t = 1`. -/
def IsNonnegativeAtOnes (y : AQTField) : Prop :=
  ∃ (p : Polynomial (MvPolynomial (Fin 2) ℚ)) (N : ℕ),
    0 ≤ valueAtOnes p ∧ y * polyToAQT aqtPoly ^ N = polyToAQT p

/-- A sum of nonnegative elements is nonnegative. -/
theorem isNonnegativeAtOnes_add {y z : AQTField} :
    IsNonnegativeAtOnes y → IsNonnegativeAtOnes z → IsNonnegativeAtOnes (y + z) := by
  rintro ⟨p, N, hp, hy⟩ ⟨p', N', hp', hz⟩
  refine ⟨p * aqtPoly ^ N' + p' * aqtPoly ^ N, N + N', ?_, ?_⟩
  · simp [valueAtOnes, aqtPoly] at hp hp' ⊢
    linarith
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hy, ← hz]
    ring

/-- A monomial is nonnegative. -/
theorem isNonnegativeAtOnes_monomial (A Q T : ℤ) :
    IsNonnegativeAtOnes (AQTField.a ^ A * AQTField.q ^ Q * AQTField.t ^ T) := by
  obtain ⟨ha, hq, ht⟩ := aqt_ne_zero
  obtain ⟨va, vq, vt⟩ := polyToAQT_vars
  refine ⟨Polynomial.C (MvPolynomial.X 0) ^ (A + (A.natAbs + Q.natAbs + T.natAbs : ℕ)).toNat *
    Polynomial.C (MvPolynomial.X 1) ^ (Q + (A.natAbs + Q.natAbs + T.natAbs : ℕ)).toNat *
    Polynomial.X ^ (T + (A.natAbs + Q.natAbs + T.natAbs : ℕ)).toNat,
    A.natAbs + Q.natAbs + T.natAbs, by simp [valueAtOnes], ?_⟩
  set N := A.natAbs + Q.natAbs + T.natAbs with hN
  have key : ∀ {x : AQTField}, x ≠ 0 → ∀ E : ℤ, E.natAbs ≤ N →
      x ^ E * x ^ N = x ^ (E + (N : ℤ)).toNat := fun {x} hx E hE => by
    rw [← zpow_natCast x N, ← zpow_add₀ hx, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, va, vq, vt,
    ← key ha A (by omega), ← key hq Q (by omega), ← key ht T (by omega),
    show polyToAQT aqtPoly = AQTField.a * AQTField.q * AQTField.t by
      rw [aqtPoly, map_mul, Polynomial.C_mul, map_mul, va, vq, vt]]
  ring

/-- A sum of coloured monomials with natural coefficients is not `-1`. -/
theorem finsum_colouredMonomial_ne_neg_one (n : ℕ) (e : ℤ) (r : ℕ) (c : ℤ × ℤ × ℤ → ℕ) :
    (∑ᶠ x, c x • colouredMonomial n e r x.1 x.2.1 x.2.2) ≠ -1 := by
  have h0 : IsNonnegativeAtOnes 0 := ⟨0, 0, by simp, by simp⟩
  have h : IsNonnegativeAtOnes (∑ᶠ x, c x • colouredMonomial n e r x.1 x.2.1 x.2.2) :=
    finsum_induction _ h0 (fun _ _ => isNonnegativeAtOnes_add) fun x => by
      induction c x with
      | zero => simpa using h0
      | succ m ih =>
        rw [succ_nsmul]
        exact isNonnegativeAtOnes_add ih (isNonnegativeAtOnes_monomial _ _ _)
  intro h1
  obtain ⟨p, N, hp, hy⟩ := h1 ▸ h
  rw [neg_one_mul, ← map_pow, ← map_neg] at hy
  rw [← polyToAQT_injective hy] at hp
  simp [valueAtOnes, aqtPoly] at hp
  linarith

/-- Negative values are no Poincaré polynomials, for any knot. -/
theorem not_isReducedSymmetricSuperpolynomial_neg_one
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsReducedSymmetricSuperpolynomial L fun r => if r = 0 then 1 else -1 := by
  rintro ⟨-, ⟨S, hfam⟩, n, w, -, hS⟩
  obtain ⟨-, -, hP⟩ := hS 1 le_rfl S hfam
  exact finsum_colouredMonomial_ne_neg_one _ _ _ _ hP.symm

end FoamCat
