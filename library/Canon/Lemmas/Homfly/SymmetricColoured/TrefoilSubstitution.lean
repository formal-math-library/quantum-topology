/-
The change of variables between the two polynomials of the trefoil.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilAPolynomial

/-!
# The change of variables for the trefoil

Eliminating the two cords from the equations of an augmentation of the cube of the generator on two
strands gives, at `U = 1`,
`λ² μ³ V² (V μ - 1) + λ V (-1 + μ - 2 μ² + 2 V μ² + V μ³ - V² μ⁴) + 1 - μ`.
At `V = t²`, `λ ↦ t⁻¹ λ`, `μ ↦ t⁻² μ` it is the polynomial of the recursion at `a = t⁻¹` divided
by `t⁻¹ (1 - t⁻² μ²)`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.exists_mul_eq_map_trefoilA`: the substitution, for any polynomial proportional
  to `Homfly.SymColour.trefoilA`.
-/

noncomputable section

open Polynomial
open scoped LaurentPolynomial

namespace Homfly.SymColour

/-- The polynomial of the augmentations of the trefoil at `U = 1`. -/
def trefoilCordPoly {R : Type*} [CommRing R] (l m V : R) : R :=
  l ^ 2 * m ^ 3 * V ^ 2 * (V * m - 1) +
    l * V * (-1 + m - 2 * m ^ 2 + 2 * V * m ^ 2 + V * m ^ 3 - V ^ 2 * m ^ 4) + (1 - m)

variable {K : Type*} [Field K] {μ t : Kˣ}

/-- **The substitution.** At `a = t⁻¹` a unit multiple of `trefoilA` is a nonzero constant times
the polynomial of the augmentations at `λ ↦ t⁻¹ λ`, `μ ↦ t⁻² μ`, `V = t²`. -/
theorem exists_mul_eq_map_trefoilA (h : (μ : K) ^ 2 ≠ (t : K) ^ 2) {r : ℤ[T;T⁻¹]} (hr : IsUnit r) :
    ∃ c : K, c ≠ 0 ∧
      trefoilCordPoly (LaurentPolynomial.C ((t⁻¹ : Kˣ) : K) * LaurentPolynomial.T 1)
          (LaurentPolynomial.C ((t⁻¹ : Kˣ) ^ 2 * μ : Kˣ) : K[T;T⁻¹])
          (LaurentPolynomial.C ((t : K) ^ 2)) =
        LaurentPolynomial.C c * toLaurent (((C (C r) * trefoilA).map
          (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom K) t⁻¹))).map
            (evalRingHom (μ : K))) := by
  set φ := LaurentPolynomial.eval₂ (Int.castRingHom K) t⁻¹ with hφ
  have ht : (t : K) ≠ 0 := t.ne_zero
  have hr' : φ r ≠ 0 := (hr.map φ).ne_zero
  have hne : (t : K)⁻¹ ^ 2 * (μ : K) ^ 2 - 1 ≠ 0 := by
    intro h0
    refine h ?_
    field_simp at h0
    linear_combination h0
  refine ⟨(φ r * (-(t : K)⁻¹ * ((t : K)⁻¹ ^ 2 * (μ : K) ^ 2 - 1)))⁻¹,
    inv_ne_zero (mul_ne_zero hr' (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero ht)) hne)), ?_⟩
  have hA : ((C (C r) * trefoilA).map (mapRingHom φ)).map (evalRingHom (μ : K)) =
      C (φ r) * (C ((t : K)⁻¹ * trefoilC₀ ((t : K)⁻¹) 1 μ) +
        C (trefoilC₁ ((t : K)⁻¹) 1 μ) * X + C ((t : K)⁻¹ * trefoilC₂ ((t : K)⁻¹) 1 μ) * X ^ 2) := by
    rw [Polynomial.map_mul, trefoilA, map_trefoilOp, Polynomial.map_mul, map_C, map_C,
      trefoilOp]
    have e : φ (LaurentPolynomial.T 1) = (t : K)⁻¹ := by simp [hφ]
    have e' := eval_trefoilC ((t : K)⁻¹) 1 (μ : K)
    rw [map_one C] at e'
    simp [e, e'.1, e'.2.1, e'.2.2]
  rw [hA]
  have key : ∀ c u p₀ p₁ p₂ : K, LaurentPolynomial.C c *
      toLaurent (C u * (C p₀ + C p₁ * X + C p₂ * X ^ 2)) =
        LaurentPolynomial.C (c * u * p₀) +
          LaurentPolynomial.C (c * u * p₁) * LaurentPolynomial.T 1 +
            LaurentPolynomial.C (c * u * p₂) * LaurentPolynomial.T 1 ^ 2 := by
    intro c u p₀ p₁ p₂
    simp only [map_mul, map_add, map_pow, toLaurent_C, toLaurent_X]
    ring
  rw [key, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  have e₀ : (φ r * (-(t : K)⁻¹ * ((t : K)⁻¹ ^ 2 * (μ : K) ^ 2 - 1)))⁻¹ * φ r *
      ((t : K)⁻¹ * trefoilC₀ ((t : K)⁻¹) 1 μ) = 1 - (t : K)⁻¹ ^ 2 * μ := by
    rw [trefoilC₀]
    field_simp
    ring
  have e₁ : (φ r * (-(t : K)⁻¹ * ((t : K)⁻¹ ^ 2 * (μ : K) ^ 2 - 1)))⁻¹ * φ r *
      trefoilC₁ ((t : K)⁻¹) 1 μ =
        (t : K)⁻¹ * (t : K) ^ 2 * (-1 + (t : K)⁻¹ ^ 2 * μ - 2 * ((t : K)⁻¹ ^ 2 * μ) ^ 2 +
          2 * (t : K) ^ 2 * ((t : K)⁻¹ ^ 2 * μ) ^ 2 + (t : K) ^ 2 * ((t : K)⁻¹ ^ 2 * μ) ^ 3 -
            ((t : K) ^ 2) ^ 2 * ((t : K)⁻¹ ^ 2 * μ) ^ 4) := by
    rw [trefoilC₁]
    field_simp
    ring
  have e₂ : (φ r * (-(t : K)⁻¹ * ((t : K)⁻¹ ^ 2 * (μ : K) ^ 2 - 1)))⁻¹ * φ r *
      ((t : K)⁻¹ * trefoilC₂ ((t : K)⁻¹) 1 μ) =
        (t : K)⁻¹ ^ 2 * ((t : K)⁻¹ ^ 2 * μ) ^ 3 * ((t : K) ^ 2) ^ 2 *
          ((t : K) ^ 2 * ((t : K)⁻¹ ^ 2 * μ) - 1) := by
    rw [trefoilC₂]
    field_simp
  rw [e₀, e₁, e₂]
  simp only [trefoilCordPoly, map_mul, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat]
  ring

end Homfly.SymColour

end
