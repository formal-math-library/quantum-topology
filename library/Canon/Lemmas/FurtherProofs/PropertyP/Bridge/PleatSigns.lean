/-
The signs of the functions of a pleated surface off the middle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Pleat
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickAngle

/-!
# The signs of the pleats

The four functions whose zeros are pleated surfaces are equal or have the same sign next to the hole
and to the marked points, and for large times.

## Main results

* `FurtherProofs.PropertyP.IsRimmed.pleat_eq_or_mul_pos`
-/

open Real

noncomputable section

namespace FurtherProofs.PropertyP

theorem abs_saddleLevel_le (z : ℂ) : |saddleLevel z| ≤ 1 := by
  rw [saddleLevel, abs_le]
  constructor <;> linarith [neg_one_le_cos (2 * π * z.re), cos_le_one (2 * π * z.re),
    neg_one_le_cos (2 * π * z.im), cos_le_one (2 * π * z.im)]

theorem saddleDist_nonneg (z : ℂ) : 0 ≤ saddleDist z := by
  rw [saddleDist]
  linarith [neg_one_le_cos (2 * π * z.re), neg_one_le_cos (2 * π * z.im)]

theorem rimBump_nonneg (a b e : ℝ) (z : ℂ) : 0 ≤ rimBump a b e z :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem rimBump_le_one (a b e : ℝ) (z : ℂ) : rimBump a b e z ≤ 1 :=
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem rimBump_eq_zero {a b e : ℝ} {z : ℂ}
    (h : a ≤ 20 * saddleDist z ∨ b * (1 - saddleLevel z ^ 2) ≤ e) : rimBump a b e z = 0 := by
  rcases h with h | h
  · rw [rimBump, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [rimBump, smoothTransition.zero_of_nonpos (by linarith : b * _ - e ≤ 0), mul_zero]

/-- The angle is not too large off a small neighbourhood of the marked point. -/
theorem abs_rimAngle_lt {s : ℝ} (h0 : 0 < s) (h : 1 / 3000 < 1 - s ^ 2) :
    |rimAngle s| < 14 / 5 := by
  have h1 : 1 / 80 < √(1 - s) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h2 : 9 / 50 < arctan (16 * √(1 - s)) := by
    rw [← arctan_tan (x := 9 / 50) (by linarith [pi_pos]) (by linarith [pi_gt_three])]
    refine arctan_strictMono ?_
    have h3 := one_sub_sq_div_two_le_cos (x := 9 / 50)
    rw [tan_eq_sin_div_cos, div_lt_iff₀ (by norm_num at h3 ⊢; linarith)]
    have h4 := sin_lt (x := 9 / 50) (by norm_num)
    norm_num at h3
    nlinarith
  rw [rimAngle, abs_lt]
  constructor <;> linarith [arctan_lt_pi_div_two (16 * √(1 - s)), pi_lt_d2]

variable {c : ℂ → ℝ} {q : ℂ × ℝ}

/-- Off small neighbourhoods of the marked points the function and its mixture with the level are
not too large. -/
theorem IsRimmed.abs_lt_of_lt (hc : IsRimmed c) {z : ℂ} (hz : z ∈ markedPlane)
    (h : 1 / 3000 < 1 - saddleLevel z ^ 2) : |c z| < 14 / 5 ∧ |mixedLevel c z| < 14 / 5 := by
  have h1 : |c z| < 14 / 5 := by
    rcases le_or_gt |saddleLevel z| (63 / 64) with h1 | h1
    · exact (hc.abs_lt hz h1).trans (by norm_num)
    · rcases lt_abs.1 h1 with h2 | h2
      · rw [hc.eq_right hz h2]
        exact abs_rimAngle_lt (by linarith) h
      · rw [hc.eq_left hz (by linarith), abs_neg]
        exact abs_rimAngle_lt (by linarith) (by rwa [neg_sq])
  exact ⟨h1, _root_.abs_lt.2 ((convex_Ioo (-(14 / 5) : ℝ) (14 / 5)).add_smul_sub_mem
    (_root_.abs_lt.1 h1) (_root_.abs_lt.1 ((abs_saddleLevel_le z).trans_lt (by norm_num)))
    ⟨rimBump_nonneg .., rimBump_le_one ..⟩)⟩

/-- **The signs off the middle.** -/
theorem IsRimmed.pleat_eq_or_mul_pos (hc : IsRimmed c) (hq : q.1 ∈ markedPlane)
    (h : 17 / 10 < saddleDist q.1 ∨ 1 - saddleLevel q.1 ^ 2 < 1 / 3000 ∨ 6 < |q.2|) :
    (levelPleat c q = foldedPleat c q ∨ 0 < foldedPleat c q * levelPleat c q) ∧
      (lowPleat c q = levelPleat c q ∨ 0 < levelPleat c q * lowPleat c q) ∧
        (flatPleat c q = lowPleat c q ∨ 0 < lowPleat c q * flatPleat c q) := by
  have h1 : rimBump 34 200 2 q.1 = 0 → levelPleat c q = foldedPleat c q := fun h1 => by
    rw [levelPleat, mixedLevel, h1, zero_mul, add_zero, foldedPleat]
  have h2 : rimBump 31 3000 1 q.1 = 0 → lowPleat c q = levelPleat c q := fun h2 => by
    rw [lowPleat, h2, zero_mul, add_zero]
  have h3 : rimBump 30 1500 1 q.1 = 0 → flatPleat c q = lowPleat c q := fun h3 => by
    rw [flatPleat, h3, zero_mul, zero_mul, sub_zero]
  by_cases h4 : 17 / 10 < saddleDist q.1 ∨ 1 - saddleLevel q.1 ^ 2 ≤ 1 / 3000
  · refine ⟨.inl (h1 (rimBump_eq_zero ?_)), .inl (h2 (rimBump_eq_zero ?_)),
      .inl (h3 (rimBump_eq_zero ?_))⟩ <;> exact h4.imp (fun h => by linarith) fun h => by linarith
  simp only [not_or, not_lt, not_le] at h4
  have h5 : 6 < |q.2| := (h.resolve_left h4.1.not_gt).resolve_left h4.2.not_gt
  obtain ⟨h6, h7⟩ := hc.abs_lt_of_lt hq h4.2
  -- the sign of the time
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * q.2 = |q.2| := by
    rcases abs_cases q.2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h, neg_one_mul]⟩
  have hpos : ∀ {a b : ℝ}, 0 < σ * a → 0 < σ * b → 0 < a * b := by
    rcases hσ with rfl | rfl <;> intro a b ha hb <;> nlinarith
  have hle : ∀ {a : ℝ}, |a| < 14 / 5 → -(14 / 5) < σ * a := fun {a} ha => by
    obtain ⟨h8, h9⟩ := _root_.abs_lt.1 ha
    rcases hσ with rfl | rfl <;> linarith
  set X := q.2 - quickAngle q.2
  set Y := lowFold q.1 q.2
  have hX : 57 / 20 < σ * X := by
    have h8 : σ * quickAngle q.2 = π := by
      rcases hσ with rfl | rfl
      · rw [one_mul, quickAngle_eq_pi (by linarith)]
      · rw [neg_one_mul, ← quickAngle_neg, quickAngle_eq_pi (by linarith)]
    rw [mul_sub, h8, hσt]
    linarith [pi_lt_d2]
  have hY : 4 < σ * Y := by
    set τ := smoothTransition (4 * saddleDist q.1 - 2)
    have h8 : 0 ≤ saddleDist q.1 + τ * (1 - saddleDist q.1) := by
      nlinarith [saddleDist_nonneg q.1, smoothTransition.nonneg (4 * saddleDist q.1 - 2),
        smoothTransition.le_one (4 * saddleDist q.1 - 2)]
    have h9 : σ * Y = 10 / 3 * |q.2| * (((10 / 3 * |q.2|) ^ 2 - 1) / 1600 +
        (saddleDist q.1 + τ * (1 - saddleDist q.1))) := by
      rw [mul_pow, sq_abs, ← hσt]
      simp only [Y, lowFold]
      ring
    rw [h9]
    nlinarith
  have hM := hle h7
  have hf : 0 < σ * foldedPleat c q := by
    rw [foldedPleat, mul_add]
    linarith [hle h6]
  have hl : 0 < σ * levelPleat c q := by
    rw [levelPleat, mul_add]
    linarith
  have hXY : 57 / 20 < σ * (X + rimBump 31 3000 1 q.1 * (Y - X)) := by
    have h8 : 57 / 20 < σ * X + rimBump 31 3000 1 q.1 * (σ * Y - σ * X) :=
      (convex_Ioi (57 / 20 : ℝ)).add_smul_sub_mem hX (hY.trans' (by norm_num))
        ⟨rimBump_nonneg .., rimBump_le_one ..⟩
    linarith
  have hw : 0 < σ * lowPleat c q := by
    rw [lowPleat, levelPleat, add_assoc, mul_add]
    linarith
  refine ⟨.inr (hpos hf hl), .inr (hpos hl hw), .inr (hpos hw ?_)⟩
  set κ := rimBump 30 1500 1 q.1 *
    smoothTransition (332 * saddleDist q.1 + 316 * saddleLevel q.1 - 2)
  have hκ0 : 0 ≤ κ := mul_nonneg (rimBump_nonneg ..) (smoothTransition.nonneg _)
  have hκ1 : κ ≤ 1 := mul_le_one₀ (rimBump_le_one ..) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)
  have h8 : σ * flatPleat c q = (1 - κ) * (σ * mixedLevel c q.1) +
      σ * (X + rimBump 31 3000 1 q.1 * (Y - X)) := by
    rw [flatPleat, lowPleat, levelPleat]
    ring
  rw [h8]
  nlinarith

end FurtherProofs.PropertyP
