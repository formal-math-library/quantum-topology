/-
The linear values of quadratic forms at a modulus.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.Triangle
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Line

/-!
# The values of the forms at a modulus

The difference of the modulus of a quadratic form from a given one is, up to a factor of positive
real part, linear in the form.  On the cone over the first side of the triangle of forms it is
given by a positive triangle when the given modulus is near the cusp of the last vertex and in
the right half.

## Main results

* `GromovWitten.exists_isPositiveTriangle_coneValue`, `GromovWitten.exists_factor`.
-/

open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- The multiple of the difference of the modulus from `τ₁` which is linear in the form. -/
def formValue (τ₁ : ℂ) (t : Fin 3 → ℝ) : ℂ :=
  (t 0 + t 1) * τ₁ ^ 2 - 2 * t 1 * τ₁ + (t 1 + t 2)

theorem formValue_eq {τ₁ : ℂ} {t : Fin 3 → ℝ} (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t) :
    formValue τ₁ t = (t 0 + t 1) * (starRingEnd ℂ (formModulus t) - τ₁) * (formModulus t - τ₁) := by
  have hpos := add_pos_of_formDet_pos ht h
  have h1 : ((t 0 : ℂ) + t 1) ≠ 0 := by exact_mod_cast hpos.ne'
  have hs : ((√(formDet t) : ℝ) : ℂ) ^ 2 = (formDet t : ℝ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.le]
  rw [formModulus, map_div₀, map_add, map_mul, map_add, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, formValue]
  generalize √(formDet t) = r at hs ⊢
  simp only [formDet] at hs
  push_cast at hs
  field_simp
  linear_combination (r : ℂ) ^ 2 * Complex.I_sq - hs

/-- The values at the vertices of the cone over the first side. -/
def coneValue (τ₁ : ℂ) : Fin 3 → ℂ :=
  ![(τ₁ - 1) ^ 2, 1, (2 * τ₁ ^ 2 - 2 * τ₁ + 2) / 3]

theorem exists_isPositiveTriangle_coneValue {τ₁ : ℂ} (him : 2 < τ₁.im) (hre : 1 / 2 < τ₁.re)
    (hre' : τ₁.re < 1) : ∃ κ : ℝ, 0 < κ ∧
      IsPositiveTriangle (fun i => κ * Complex.I * coneValue τ₁ i) ∧
        ∀ i, ‖κ * Complex.I * coneValue τ₁ i‖ < 1 := by
  set κ : ℝ := (1 + ∑ i, ‖coneValue τ₁ i‖)⁻¹
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, ⟨?_, ?_⟩, fun i => ?_⟩
  · set N : ℝ := τ₁.re ^ 2 + τ₁.im ^ 2 + 1 - τ₁.re
    have hN : 0 < N := by nlinarith
    refine ⟨![(2 * τ₁.re - 1) / N, (τ₁.re ^ 2 + τ₁.im ^ 2 - 1) / N, 3 * (1 - τ₁.re) / N],
      fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact div_pos (by linarith) hN
      · exact div_pos (by nlinarith) hN
      · exact div_pos (by linarith) hN
    · simp only [Fin.sum_univ_three, Matrix.cons_val]
      field_simp
      simp only [N]
      ring
    · have hτ : τ₁ = τ₁.re + τ₁.im * Complex.I := (Complex.re_add_im τ₁).symm
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have key : ((2 * τ₁.re - 1 : ℝ) : ℂ) * (τ₁ - 1) ^ 2 + (τ₁.re ^ 2 + τ₁.im ^ 2 - 1 : ℝ) +
          (3 * (1 - τ₁.re) : ℝ) * ((2 * τ₁ ^ 2 - 2 * τ₁ + 2) / 3) = 0 := by
        generalize τ₁.re = a at hτ ⊢
        generalize τ₁.im = b at hτ ⊢
        subst hτ
        push_cast
        linear_combination (b : ℂ) ^ 2 * Complex.I_sq
      simp only [Fin.sum_univ_three, coneValue, Matrix.cons_val]
      rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_div]
      linear_combination (κ * Complex.I / N) * key
  · have h : ∀ i, (κ * Complex.I * coneValue τ₁ i).re = -(κ * (coneValue τ₁ i).im) ∧
        (κ * Complex.I * coneValue τ₁ i).im = κ * (coneValue τ₁ i).re := fun i => by
      simp [Complex.mul_re, Complex.mul_im]
    simp only [Complex.sub_re, Complex.sub_im, (h _).1, (h _).2]
    have hD : 0 < (1 - τ₁.re + τ₁.re ^ 2 + τ₁.im ^ 2) * τ₁.im := by
      refine mul_pos ?_ (by linarith)
      nlinarith
    have h2 := mul_pos (mul_pos hκ hκ) hD
    simp only [coneValue, Matrix.cons_val, pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination (2 / 3) * h2
  · have h1 : ‖coneValue τ₁ i‖ < 1 + ∑ i, ‖coneValue τ₁ i‖ := by
      have := Finset.single_le_sum (f := fun i => ‖coneValue τ₁ i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)
      linarith
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      inv_mul_lt_iff₀ (by positivity), mul_one]
    exact h1

/-- The difference of the modulus is the value up to a factor of positive real part. -/
theorem exists_factor {τ₁ : ℂ} {t : Fin 3 → ℝ} (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t)
    (h₁ : 0 < τ₁.im) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℂ, 0 < K.re ∧ formModulus t - τ₁ = K * (κ * Complex.I * formValue τ₁ t) := by
  have hpos := add_pos_of_formDet_pos ht h
  have him := formModulus_im_pos ht h
  set τ := formModulus t
  set D : ℂ := Complex.I * (starRingEnd ℂ τ - τ₁)
  have hD : 0 < D.re := by
    simp only [D, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.conj_im,
      zero_mul, one_mul]
    linarith
  have hD0 : D ≠ 0 := fun h0 => by simp [h0] at hD
  refine ⟨((κ * (t 0 + t 1))⁻¹ : ℝ) * D⁻¹, ?_, ?_⟩
  · rw [Complex.re_ofReal_mul, Complex.inv_re]
    have := Complex.normSq_pos.2 hD0
    positivity
  · have h1 : ((t 0 : ℂ) + t 1) ≠ 0 := by exact_mod_cast hpos.ne'
    have h2 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    rw [formValue_eq ht h, show (κ * Complex.I * ((t 0 + t 1) *
      (starRingEnd ℂ (formModulus t) - τ₁) * (formModulus t - τ₁)) : ℂ) =
        κ * (t 0 + t 1) * D * (τ - τ₁) by ring]
    push_cast
    field_simp

end GromovWitten
