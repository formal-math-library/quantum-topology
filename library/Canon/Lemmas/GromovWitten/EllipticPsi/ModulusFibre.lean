/-
The points of the triangle of quadratic forms with a given torus.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.Triangle

/-!
# The fibres of the triangle

The torus of a point of the triangle of quadratic forms whose last coordinate is the largest
determines the modulus, when it has a modulus of large imaginary part and positive real part less
than `1`.

## Main results

* `GromovWitten.formModulus_eq_of_torusClass_eq`.
-/

open Set Function StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {t : Fin 3 → ℝ} {τ₁ : ℂ}

theorem formModulus_re (t : Fin 3 → ℝ) : (formModulus t).re = t 1 / (t 0 + t 1) := by
  rw [formModulus, ← Complex.ofReal_add, Complex.div_ofReal_re]
  simp

/-- The imaginary part when the last coordinate is the largest. -/
theorem half_lt_formModulus_im (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t) (h0 : t 0 ≤ t 2)
    (h1 : t 1 ≤ t 2) : 1 / 2 < (formModulus t).im := by
  have hpos := add_pos_of_formDet_pos ht h
  rw [formModulus_im, lt_div_iff₀ hpos]
  refine Real.lt_sqrt_of_sq_lt ?_
  unfold formDet
  nlinarith [mul_nonneg (ht 0) (ht 1), mul_nonneg hpos.le (sub_nonneg.2 h0),
    mul_nonneg hpos.le (sub_nonneg.2 h1), mul_pos hpos hpos]

/-- **The torus determines the modulus.** -/
theorem formModulus_eq_of_torusClass_eq (ht : ∀ i, 0 ≤ t i) (h : 0 < formDet t) (h0 : t 0 ≤ t 2)
    (h1 : t 1 ≤ t 2) (him : 2 ≤ τ₁.im) (hre : 0 < τ₁.re) (hre' : τ₁.re < 1)
    (he : torusClass (formModulus t) ![0] = torusClass τ₁ ![0]) : formModulus t = τ₁ := by
  have hτ := half_lt_formModulus_im ht h h0 h1
  have hτ0 := formModulus_im_pos ht h
  have hτ₁ : 0 < τ₁.im := by linarith
  have hr0 : 0 ≤ (formModulus t).re := by
    rw [formModulus_re]
    exact div_nonneg (ht 1) (add_pos_of_formDet_pos ht h).le
  have hr1 : (formModulus t).re ≤ 1 := by
    rw [formModulus_re, div_le_one (add_pos_of_formDet_pos ht h)]
    linarith [ht 0]
  obtain ⟨c, hc, -⟩ := exists_mul_of_torusClass_eq (isAdmissibleTorus_one hτ0)
    (isAdmissibleTorus_one hτ₁) he (i := 0) rfl rfl
  set τ := formModulus t
  obtain ⟨a, b, hab⟩ := (hc.2 1).2 (isPeriod_one τ)
  obtain ⟨m, k, hmk⟩ := (hc.2 c⁻¹).1 (by rw [mul_inv_cancel₀ hc.1]; exact isPeriod_one τ₁)
  rw [mul_one] at hab
  have hone : ∀ n : ℤ, n ≠ 0 → (1 : ℝ) ≤ |(n : ℝ)| := fun n hn => by
    exact_mod_cast Int.one_le_abs hn
  have hcc : ‖c‖ * ‖c⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hc.1, norm_one]
  have hb : b = 0 := by
    by_contra hb
    have h2 : 2 ≤ ‖c‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm c)
      rw [hab]
      simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
        add_zero, zero_add, abs_mul, abs_of_pos hτ₁]
      nlinarith [hone b hb]
    have h3 : ‖c⁻¹‖ ≤ 1 / 2 := by nlinarith [norm_nonneg c⁻¹]
    have hk : k = 0 := by
      by_contra hk
      have h4 := (Complex.abs_im_le_norm c⁻¹).trans h3
      rw [hmk] at h4
      simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
        add_zero, zero_add, abs_mul, abs_of_pos hτ0] at h4
      nlinarith [hone k hk]
    have hm : m = 0 := by
      by_contra hm
      rw [hmk, hk, Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast] at h3
      linarith [hone m hm]
    exact inv_ne_zero hc.1 (by rw [hmk, hk, hm]; simp)
  rw [hb, Int.cast_zero, zero_mul, add_zero] at hab
  have ha0 : a ≠ 0 := fun h => hc.1 (by rw [hab, h, Int.cast_zero])
  have hk : k = 0 := by
    have h5 := congrArg Complex.im ((mul_inv_cancel₀ hc.1).symm.trans (by rw [hmk, hab]))
    simp only [Complex.one_im, Complex.mul_im, Complex.add_im, Complex.intCast_im,
      Complex.intCast_re, zero_mul, add_zero, zero_add] at h5
    have h6 : (a : ℝ) * k = 0 :=
      (mul_eq_zero.1 (by linarith : (a * k : ℝ) * τ.im = 0)).resolve_right hτ0.ne'
    exact_mod_cast (mul_eq_zero.1 h6).resolve_left (by exact_mod_cast ha0)
  have ham : a * m = 1 := by
    have h5 := mul_inv_cancel₀ hc.1
    rw [hmk, hab, hk, Int.cast_zero, zero_mul, add_zero] at h5
    exact_mod_cast h5
  -- the periods agree
  have hper : IsPeriod τ₁ τ ∧ IsPeriod τ τ₁ := by
    have h7 := (hc.2 τ).2 (isPeriod_self τ)
    have h8 := fun h => (hc.2 (a * τ₁)).1 h
    rcases Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one m ham) with h | h
    · rw [hab, h] at h7 h8
      exact ⟨by simpa using h7, by simpa using h8 (by simpa using isPeriod_self τ₁)⟩
    · rw [hab, h] at h7 h8
      exact ⟨isPeriod_neg_iff.1 (by simpa using h7),
        isPeriod_neg_iff.1 (by simpa using h8 (by simpa using isPeriod_self τ₁))⟩
  obtain ⟨⟨p, q, hpq⟩, p', q', hpq'⟩ := hper
  have him1 := congrArg Complex.im hpq
  have him2 := congrArg Complex.im hpq'
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
    add_zero, zero_add] at him1 him2
  have hq : (q : ℝ) * q' = 1 := by
    rw [him2, ← mul_assoc] at him1
    exact mul_right_cancel₀ hτ0.ne' (him1.symm.trans (one_mul _).symm)
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := pos_of_mul_pos_left (him1 ▸ hτ0) hτ₁.le
    exact_mod_cast this
  have hq1 : q = 1 := Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast hq) |>.resolve_right
    (by omega)
  have hre1 := congrArg Complex.re hpq
  simp only [hq1, Int.cast_one, one_mul, Complex.add_re, Complex.intCast_re] at hre1
  have hp : p = 0 := by
    by_contra hp
    have h9 : |(p : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    exact absurd (hone p hp) (not_le.2 h9)
  rw [hpq, hp, hq1]
  simp

end GromovWitten
