import Canon.Lemmas.Montesinos.RogersCochain
import Canon.Published2.RogersDilogarithm

/-!
# The Rogers dilogarithm of four points of the real projective line

The proofs use a Rogers dilogarithm of real cross-ratios, `RogersCochain.ofRatio`, and the cochain
`RogersCochain.value` of four vectors of the plane. The official notions are
`Published2.RogersDilogarithm.ofRatio` and `Published2.RogersDilogarithm.cochain`.

## Main results

* `Published2.Links.Dilogarithm.centred_eq`: the functions on the unit interval differ by `π² / 12`.
* `Published2.Links.Dilogarithm.ofRatio_eq_iff`: the functions of a cross-ratio are equal at all
  numbers but `0` and `1`, which are no cross-ratios of distinct points.
* `Published2.Links.Dilogarithm.value_eq_cochain`: the cochains are equal.
-/

open CrossRatioCocycle (area ratio)
open Real

namespace Published2.Links.Dilogarithm

/-- The centred Rogers dilogarithm is the official one and `π² / 12`. -/
theorem centred_eq (x : ℝ) :
    RogersCochain.centred x = RogersDilogarithm.real x + π ^ 2 / 12 := by
  rw [RogersCochain.centred, RogersDilogarithm.real, Complex.rogersDilogAt, RogersSheets.principal]
  ring_nf

/-- The two Rogers dilogarithms of a real cross-ratio are equal. -/
theorem ofRatio_eq {r : ℝ} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    RogersCochain.ofRatio r = RogersDilogarithm.ofRatio r := by
  rw [RogersCochain.ofRatio, RogersDilogarithm.ofRatio]
  simp only [centred_eq]
  rcases lt_or_gt_of_ne h0 with h | h
  · rw [if_pos h, if_neg fun h' ↦ h'.1.not_gt h, if_neg (by linarith), if_pos h]
  · rcases lt_or_gt_of_ne h1 with h' | h'
    · rw [if_neg h.not_gt, if_pos h', if_pos ⟨h, h'⟩]
    · rw [if_neg h.not_gt, if_neg h'.not_gt, if_neg fun h'' ↦ h''.2.not_gt h', if_pos h']

/-- The default of the official function at `0`. -/
theorem ofRatio_zero : RogersDilogarithm.ofRatio 0 = 0 := by simp [RogersDilogarithm.ofRatio]

/-- The default of the official function at `1`. -/
theorem ofRatio_one : RogersDilogarithm.ofRatio 1 = 0 := by simp [RogersDilogarithm.ofRatio]

/-- The dilogarithm at `1`. -/
theorem dilog_one : Complex.dilog 1 = (π ^ 2 / 6 : ℝ) := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      Complex.log (1 - (t : ℂ) * 1) / t = ((Real.log (1 - t) / t : ℝ) : ℂ) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log (by linarith [ht.2]), Complex.ofReal_div]
  rw [Complex.dilog, intervalIntegral.integral_congr h, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    Kontsevich.integral_log_one_sub_div, ← Complex.ofReal_neg, neg_neg]

/-- **The Rogers dilogarithm of a real cross-ratio.** The two functions are equal exactly at the
numbers other than `0` and `1`. -/
theorem ofRatio_eq_iff (r : ℝ) :
    RogersCochain.ofRatio r = RogersDilogarithm.ofRatio r ↔ r ≠ 0 ∧ r ≠ 1 := by
  have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 pi_ne_zero
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ofRatio_eq h.1 h.2⟩
  · rintro rfl
    have h0 : Complex.dilog 0 = 0 := by simp [Complex.dilog]
    have e : RogersCochain.ofRatio 0 = -(π ^ 2 / 6) + π ^ 2 / 12 := by
      rw [RogersCochain.ofRatio, if_neg (lt_irrefl _), if_pos one_pos, RogersCochain.centred,
        RogersSheets.principal, Complex.ofReal_zero, h0, Complex.log_zero, zero_mul, zero_div,
        add_zero, zero_sub, Complex.neg_re]
      norm_cast
    rw [e, ofRatio_zero] at h
    exact hπ (by linarith)
  · rintro rfl
    have e : RogersCochain.ofRatio 1 = -(π ^ 2 / 12) := by
      rw [RogersCochain.ofRatio, if_neg zero_le_one.not_gt, if_neg (lt_irrefl _), inv_one,
        RogersCochain.centred, RogersSheets.principal, Complex.ofReal_one, dilog_one,
        Complex.log_one, zero_mul, zero_div, add_zero]
      norm_cast
      simp
    rw [e, ofRatio_one] at h
    exact hπ (by linarith)

/-- **The Rogers dilogarithm of four vectors.** The two cochains are equal. -/
theorem value_eq_cochain (a b c d : ℝ × ℝ) :
    RogersCochain.value a b c d =
      RogersDilogarithm.cochain ![![a.1, a.2], ![b.1, b.2], ![c.1, c.2], ![d.1, d.2]] := by
  have hr : RogersDilogarithm.cochain ![![a.1, a.2], ![b.1, b.2], ![c.1, c.2], ![d.1, d.2]] =
      RogersDilogarithm.ofRatio (ratio a b c d) := by
    rw [RogersDilogarithm.cochain]
    congr 1
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val]
    rw [ratio, area, area, area, area]
    ring
  rw [hr, RogersCochain.value]
  split_ifs with h
  · exact ofRatio_eq (CrossRatioCocycle.ratio_ne_zero h) (CrossRatioCocycle.ratio_ne_one h)
  · have key : area a d * area b c = area b d * area a c - area a b * area c d := by
      simp only [area]
      ring
    rcases eq_or_ne (area b d * area a c) 0 with h0 | h0
    · rw [ratio, h0, div_zero, ofRatio_zero]
    · rcases eq_or_ne (area a d * area b c) 0 with h1 | h1
      · rw [ratio, h1, zero_div, ofRatio_zero]
      · have h2 : area a b * area c d = 0 := by
          by_contra h2
          exact h ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h0, left_ne_zero_of_mul h1,
            right_ne_zero_of_mul h1, left_ne_zero_of_mul h0, right_ne_zero_of_mul h2⟩
        rw [ratio, key, h2, sub_zero, div_self h0, ofRatio_one]

end Published2.Links.Dilogarithm
