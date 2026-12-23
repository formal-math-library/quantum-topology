/-
A framing of the 3-sphere for the standard Heegaard diagram of genus one: the zeros of the
combing.
-/
import Canon.Lemmas.Kuperberg.CliffordFrameDefs

/-!
# The zeros of the combing of the Clifford torus for the turned frame

The first frame vector is normal to the torus at exactly four points.
-/

namespace Kuperberg

/-- On the two circles, if `w² = 1` with `Im w = 0` then the angles are one of four pairs. -/
private theorem fcz_cases_of_re_sq {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) (hs : sB = -sA) (hF : cliffRe cA sA cB sB ^ 2 = 1) :
    (cA = 1 ∧ sA = 0 ∧ cB = -1 ∧ sB = 0) ∨ (cA = -1 ∧ sA = 0 ∧ cB = 1 ∧ sB = 0) ∨
      (cA = 3 / 5 ∧ sA = -4 / 5 ∧ cB = -3 / 5 ∧ sB = 4 / 5) ∨
      (cA = -3 / 5 ∧ sA = -4 / 5 ∧ cB = 3 / 5 ∧ sB = 4 / 5) := by
  subst hs
  have hc : (cB - cA) * (cB + cA) = 0 := by linear_combination hB - hA
  rcases mul_eq_zero.1 hc with hc | hc
  · -- `cos B = cos A`: then `w = 0`
    have hcB : cB = cA := by linarith
    subst hcB
    have h0 : cliffRe cB sA cB (-sA) = 0 := by unfold cliffRe; ring
    rw [h0] at hF
    norm_num at hF
  · -- `cos B = -cos A`: then `w = cos A (1 - (5 / 6) sin A)`
    have hcB : cB = -cA := by linarith
    subst hcB
    have hR : cliffRe cA sA (-cA) (-sA) = cA * (1 - 5 / 6 * sA) := by unfold cliffRe; ring
    rw [hR] at hF
    have hpoly : sA * ((5 * sA + 4) * (5 * sA ^ 2 - 16 * sA + 15)) = 0 := by
      linear_combination (-36 : ℝ) * hF + 36 * (1 - 5 / 6 * sA) ^ 2 * hA
    have hq : 5 * sA ^ 2 - 16 * sA + 15 ≠ 0 := by nlinarith [sq_nonneg (sA - 8 / 5)]
    rcases mul_eq_zero.1 hpoly with hs0 | hs1
    · -- `sin A = 0`
      subst hs0
      have hcA : (cA - 1) * (cA + 1) = 0 := by linear_combination hA
      rcases mul_eq_zero.1 hcA with h | h
      · left
        have : cA = 1 := by linarith
        subst this
        norm_num
      · right; left
        have : cA = -1 := by linarith
        subst this
        norm_num
    · -- `sin A = -4 / 5`
      have hs2 : 5 * sA + 4 = 0 := (mul_eq_zero.1 hs1).resolve_right hq
      have hsA : sA = -4 / 5 := by linarith
      subst hsA
      have hcA : (cA - 3 / 5) * (cA + 3 / 5) = 0 := by linear_combination hA
      rcases mul_eq_zero.1 hcA with h | h
      · right; right; left
        have : cA = 3 / 5 := by linarith
        subst this
        norm_num
      · right; right; right
        have : cA = -3 / 5 := by linarith
        subst this
        norm_num

/-- The four zeros of the combing, in angle coordinates: the base points `(0, π)` and `(π, 0)` of
the two circles and the two points with `cos A = ± 3 / 5`, `sin A = -4 / 5`, `B = A + π`. -/
theorem cliff_zero_cases {cA sA cB sB : ℝ} (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (h1 : cliffN1 cA sA cB sB = 0) (h2 : cliffN2 cA sA cB sB = 0) :
    (cA = 1 ∧ sA = 0 ∧ cB = -1 ∧ sB = 0) ∨ (cA = -1 ∧ sA = 0 ∧ cB = 1 ∧ sB = 0) ∨
      (cA = 3 / 5 ∧ sA = -4 / 5 ∧ cB = -3 / 5 ∧ sB = 4 / 5) ∨
      (cA = -3 / 5 ∧ sA = -4 / 5 ∧ cB = 3 / 5 ∧ sB = 4 / 5) := by
  have hD : (cA * cB + sA * sB) ^ 2 + (cA * sB - sA * cB) ^ 2 = 1 := by
    linear_combination (cB ^ 2 + sB ^ 2) * hA + hB
  unfold cliffN1 at h1
  unfold cliffN2 at h2
  -- the real and the imaginary part of `1 - w²` vanish
  have hE : 1 - cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2 = 0 := by
    linear_combination (-(cA * cB + sA * sB)) * h1 + (-(cA * sB - sA * cB)) * h2 +
      (-(1 - cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2)) * hD
  have hP : cliffRe cA sA cB sB * cliffIm cA sA cB sB = 0 := by
    linear_combination (-(cA * sB - sA * cB) / 2) * h1 + ((cA * cB + sA * sB) / 2) * h2 +
      (-(cliffRe cA sA cB sB * cliffIm cA sA cB sB)) * hD
  have hI : cliffIm cA sA cB sB = 0 := by
    rcases mul_eq_zero.1 hP with h | h
    · rw [h] at hE
      nlinarith [sq_nonneg (cliffIm cA sA cB sB)]
    · exact h
  have hF : cliffRe cA sA cB sB ^ 2 = 1 := by
    rw [hI] at hE
    linarith
  have hs : sB = -sA := by
    unfold cliffIm at hI
    linarith
  exact fcz_cases_of_re_sq hA hB hs hF

/-- The rational parametrisation stays on the unit circle. -/
theorem cliffCos_sq_add_cliffSin_sq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (κ v : ℝ) :
    cliffCos c s κ v ^ 2 + cliffSin c s κ v ^ 2 = 1 := by
  have h0 : (1 + κ ^ 2 * v ^ 2) ≠ 0 := by positivity
  unfold cliffCos cliffSin
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h0)]
  linear_combination ((1 - κ ^ 2 * v ^ 2) ^ 2 + (2 * κ * v) ^ 2) * h

/-- The cosine of the chart of parameter `1 / 2` centred at the angle `0`. -/
private theorem fcz_cos_pos (v : ℝ) : cliffCos 1 0 (1 / 2) v * (4 + v ^ 2) = 4 - v ^ 2 := by
  have h0 : (1 + (1 / 2 : ℝ) ^ 2 * v ^ 2) ≠ 0 := by positivity
  unfold cliffCos
  field_simp
  ring

/-- The sine of the chart of parameter `1 / 2` centred at the angle `0`. -/
private theorem fcz_sin_pos (v : ℝ) : cliffSin 1 0 (1 / 2) v * (4 + v ^ 2) = 4 * v := by
  have h0 : (1 + (1 / 2 : ℝ) ^ 2 * v ^ 2) ≠ 0 := by positivity
  unfold cliffSin
  field_simp
  ring

/-- The cosine of the chart of parameter `1 / 2` centred at the angle `π`. -/
private theorem fcz_cos_neg (v : ℝ) : cliffCos (-1) 0 (1 / 2) v * (4 + v ^ 2) = -(4 - v ^ 2) := by
  have h0 : (1 + (1 / 2 : ℝ) ^ 2 * v ^ 2) ≠ 0 := by positivity
  unfold cliffCos
  field_simp
  ring

/-- The sine of the chart of parameter `1 / 2` centred at the angle `π`. -/
private theorem fcz_sin_neg (v : ℝ) : cliffSin (-1) 0 (1 / 2) v * (4 + v ^ 2) = -(4 * v) := by
  have h0 : (1 + (1 / 2 : ℝ) ^ 2 * v ^ 2) ≠ 0 := by positivity
  unfold cliffSin
  field_simp
  ring

/-- The base point of the lower circle is the only zero in the unit disc of its chart. -/
theorem cliff_zero_lower_chart {v₀ v₁ : ℝ} (hv : v₀ ^ 2 + v₁ ^ 2 ≤ 1)
    (h1 : cliffN1 (cliffCos 1 0 (1 / 2) v₀) (cliffSin 1 0 (1 / 2) v₀)
      (cliffCos (-1) 0 (1 / 2) v₁) (cliffSin (-1) 0 (1 / 2) v₁) = 0)
    (h2 : cliffN2 (cliffCos 1 0 (1 / 2) v₀) (cliffSin 1 0 (1 / 2) v₀)
      (cliffCos (-1) 0 (1 / 2) v₁) (cliffSin (-1) 0 (1 / 2) v₁) = 0) :
    v₀ = 0 ∧ v₁ = 0 := by
  have hc0 := fcz_cos_pos v₀
  have hs0 := fcz_sin_pos v₀
  have hc1 := fcz_cos_neg v₁
  have hs1 := fcz_sin_neg v₁
  rcases cliff_zero_cases (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _)
    (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _) h1 h2 with
    ⟨-, hsA, -, hsB⟩ | ⟨hcA, -, -, -⟩ | ⟨hcA, -, hcB, -⟩ | ⟨hcA, -, -, -⟩
  · rw [hsA] at hs0
    rw [hsB] at hs1
    exact ⟨by linarith, by linarith⟩
  · rw [hcA] at hc0
    nlinarith [sq_nonneg v₀]
  · rw [hcA] at hc0
    rw [hcB] at hc1
    nlinarith [sq_nonneg v₀, sq_nonneg v₁]
  · rw [hcA] at hc0
    nlinarith [sq_nonneg v₀, sq_nonneg v₁]

/-- The base point of the upper circle is the only zero in the unit disc of its chart. -/
theorem cliff_zero_upper_chart {v₀ v₁ : ℝ} (hv : v₀ ^ 2 + v₁ ^ 2 ≤ 1)
    (h1 : cliffN1 (cliffCos (-1) 0 (1 / 2) v₀) (cliffSin (-1) 0 (1 / 2) v₀)
      (cliffCos 1 0 (1 / 2) v₁) (cliffSin 1 0 (1 / 2) v₁) = 0)
    (h2 : cliffN2 (cliffCos (-1) 0 (1 / 2) v₀) (cliffSin (-1) 0 (1 / 2) v₀)
      (cliffCos 1 0 (1 / 2) v₁) (cliffSin 1 0 (1 / 2) v₁) = 0) :
    v₀ = 0 ∧ v₁ = 0 := by
  have hc0 := fcz_cos_neg v₀
  have hs0 := fcz_sin_neg v₀
  have hc1 := fcz_cos_pos v₁
  have hs1 := fcz_sin_pos v₁
  rcases cliff_zero_cases (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _)
    (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _) h1 h2 with
    ⟨hcA, -, -, -⟩ | ⟨-, hsA, -, hsB⟩ | ⟨hcA, -, -, -⟩ | ⟨hcA, -, hcB, -⟩
  · rw [hcA] at hc0
    nlinarith [sq_nonneg v₀]
  · rw [hsA] at hs0
    rw [hsB] at hs1
    exact ⟨by linarith, by linarith⟩
  · rw [hcA] at hc0
    nlinarith [sq_nonneg v₀, sq_nonneg v₁]
  · rw [hcA] at hc0
    rw [hcB] at hc1
    nlinarith [sq_nonneg v₀, sq_nonneg v₁]

/-- The two other zeros are the points `± (1 / 2, 1 / 2)` of the chart centred at
`(0, -1, 0, 1) / √2` with `κ = 2 / 3`. -/
theorem cliff_zero_two_chart :
    (cliffCos 0 (-1) (2 / 3) (1 / 2) = 3 / 5 ∧ cliffSin 0 (-1) (2 / 3) (1 / 2) = -4 / 5 ∧
        cliffCos 0 1 (2 / 3) (1 / 2) = -3 / 5 ∧ cliffSin 0 1 (2 / 3) (1 / 2) = 4 / 5) ∧
      (cliffCos 0 (-1) (2 / 3) (-1 / 2) = -3 / 5 ∧ cliffSin 0 (-1) (2 / 3) (-1 / 2) = -4 / 5 ∧
        cliffCos 0 1 (2 / 3) (-1 / 2) = 3 / 5 ∧ cliffSin 0 1 (2 / 3) (-1 / 2) = 4 / 5) := by
  unfold cliffCos cliffSin
  norm_num

/-- The unit disc of the chart centred at `(0, -1, 0, 1) / √2` with `κ = 2 / 3` meets neither
the lower circle `(cos B, sin B) = (-1, 0)` nor the upper circle `(cos A, sin A) = (-1, 0)`. -/
theorem cliff_two_chart_off_circles {v : ℝ} (hv : v ^ 2 ≤ 1) :
    ¬ (cliffCos 0 1 (2 / 3) v = -1 ∧ cliffSin 0 1 (2 / 3) v = 0) ∧
      ¬ (cliffCos 0 (-1) (2 / 3) v = -1 ∧ cliffSin 0 (-1) (2 / 3) v = 0) := by
  have h0 : (1 + (2 / 3 : ℝ) ^ 2 * v ^ 2) ≠ 0 := by positivity
  constructor
  · rintro ⟨hc, -⟩
    unfold cliffCos at hc
    rw [div_eq_iff h0] at hc
    nlinarith [sq_nonneg (2 * v / 3 - 1), sq_nonneg v]
  · rintro ⟨hc, -⟩
    unfold cliffCos at hc
    rw [div_eq_iff h0] at hc
    nlinarith [sq_nonneg (2 * v / 3 + 1), sq_nonneg v]

end Kuperberg
