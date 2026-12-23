/-
A homeomorphism of the plane which is the identity off the disc of radius two and sweeps the unit
disc, less a neighbourhood of one of its inner points, out into the annulus.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Sweeping a punctured disc into a collar

A Möbius transformation of the disc, faded out over the annulus, carries a given point to the
origin, and a radial stretch then blows a small disc around the origin up to the unit disc.

## Main results

* `HandleCalculus.Gamma4.exists_homeomorph_sweep`
-/

noncomputable section

open Set Metric
open scoped ComplexConjugate

namespace HandleCalculus.Gamma4

/-- The Möbius transformation of the disc taking `a` to the origin. -/
def discMove (a u : ℂ) : ℂ := (u - a) / (1 - conj a * u)

/-- Its denominator does not vanish. -/
theorem discMove_denom_ne_zero {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ ≤ 1) :
    1 - conj a * u ≠ 0 := fun h => by
  have h1 : ‖conj a * u‖ = 1 := by rw [← sub_eq_zero.1 h]; simp
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg u]

/-- It keeps the closed disc and the circle. -/
theorem norm_discMove {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ ≤ 1) :
    ‖discMove a u‖ ≤ 1 ∧ (‖u‖ = 1 → ‖discMove a u‖ = 1) := by
  have key : Complex.normSq (1 - conj a * u) - Complex.normSq (u - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq u) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [Complex.normSq_eq_norm_sq] at key
  have hd : 0 < ‖1 - conj a * u‖ := norm_pos_iff.2 (discMove_denom_ne_zero ha hu)
  have hpos : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg u])
  refine ⟨?_, fun h => ?_⟩
  · rw [discMove, norm_div, div_le_one hd]
    nlinarith [norm_nonneg (u - a)]
  · rw [discMove, norm_div, div_eq_one_iff_eq hd.ne',
      ← sq_eq_sq₀ (norm_nonneg _) hd.le]
    rw [h] at key
    linarith

/-- It is undone by the transformation of `-a`. -/
theorem discMove_neg_discMove {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ ≤ 1) :
    discMove (-a) (discMove a u) = u := by
  have h1 := discMove_denom_ne_zero ha hu
  have h2 : 1 - conj (-a) * discMove a u ≠ 0 :=
    discMove_denom_ne_zero (by rwa [norm_neg]) (norm_discMove ha hu).1
  rw [discMove, div_eq_iff h2, discMove, map_neg]
  linear_combination (u - a) * mul_inv_cancel₀ h1

/-- The faded Möbius transformation: on the circle of radius `s ≥ 1` it is that of
`max (2 - s) 0 • a`. -/
def fadeMove (a w : ℂ) : ℂ :=
  max ‖w‖ 1 • discMove (max (2 - max ‖w‖ 1) 0 • a) ((max ‖w‖ 1)⁻¹ • w)

/-- Faded transformations keep the radius beyond one, and the disc. -/
theorem fadeMove_spec {a : ℂ} (ha : ‖a‖ < 1) (w : ℂ) :
    max ‖fadeMove a w‖ 1 = max ‖w‖ 1 ∧ fadeMove (-a) (fadeMove a w) = w := by
  set s := max ‖w‖ 1 with hs
  have hs1 : 1 ≤ s := le_max_right _ _
  have hb : ‖max (2 - s) 0 • a‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    have : max (2 - s) 0 ≤ 1 := max_le (by linarith) zero_le_one
    nlinarith [norm_nonneg a, le_max_right (2 - s) 0]
  have hn : ‖s⁻¹ • w‖ = ‖w‖ / s := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_eq_div]
  have hu : ‖s⁻¹ • w‖ ≤ 1 := by
    rw [hn, div_le_one (by linarith)]; exact le_max_left _ _
  obtain ⟨hle, heq⟩ := norm_discMove hb hu
  have hnorm : ‖fadeMove a w‖ = s * ‖discMove (max (2 - s) 0 • a) (s⁻¹ • w)‖ := by
    rw [fadeMove, ← hs, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hkeep : max ‖fadeMove a w‖ 1 = s := by
    rcases le_or_gt ‖w‖ 1 with h | h
    · have h1 : s = 1 := max_eq_right h
      rw [hnorm, h1, one_mul, max_eq_right (by simpa [h1] using hle)]
    · have h1 : s = ‖w‖ := max_eq_left h.le
      rw [hnorm, heq (by rw [hn, h1, div_self (by linarith)]), mul_one, max_eq_left hs1]
  refine ⟨hkeep, ?_⟩
  rw [fadeMove, hkeep, fadeMove, ← hs, smul_smul, inv_mul_cancel₀ (by linarith), one_smul,
    smul_neg, discMove_neg_discMove hb hu, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]

/-- Faded transformations are continuous. -/
theorem continuous_fadeMove {a : ℂ} (ha : ‖a‖ < 1) : Continuous (fadeMove a) := by
  have hs : Continuous fun w : ℂ => max ‖w‖ 1 := continuous_norm.max continuous_const
  have hpos : ∀ w : ℂ, max ‖w‖ 1 ≠ 0 := fun w => (lt_max_of_lt_right one_pos).ne'
  have hu : Continuous fun w : ℂ => (max ‖w‖ 1)⁻¹ • w := (hs.inv₀ hpos).smul continuous_id
  have hb : Continuous fun w : ℂ => max (2 - max ‖w‖ 1) 0 • a :=
    ((continuous_const.sub hs).max continuous_const).smul continuous_const
  refine hs.smul ((hu.sub hb).div (continuous_const.sub
    ((Complex.continuous_conj.comp hb).mul hu)) fun w => discMove_denom_ne_zero ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
    have : max (2 - max ‖w‖ 1) 0 ≤ 1 := max_le (by linarith [le_max_right ‖w‖ 1]) zero_le_one
    nlinarith [norm_nonneg a, le_max_right (2 - max ‖w‖ 1) 0]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (lt_max_of_lt_right one_pos).le,
      inv_mul_le_one₀ (lt_max_of_lt_right one_pos)]
    exact le_max_left _ _

/-- The radial stretch: the factor that multiplies points of norm `r`. -/
def stretchFactor (ε r : ℝ) : ℝ :=
  if r ≤ ε then ε⁻¹ else if r ≤ 2 then (1 + (r - ε) / (2 - ε)) / r else 1

/-- The inverse stretch. -/
def shrinkFactor (ε r : ℝ) : ℝ :=
  if r ≤ 1 then ε else if r ≤ 2 then (ε + (r - 1) * (2 - ε)) / r else 1

/-- The stretch and its inverse are continuous. -/
theorem continuous_stretchFactor {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    Continuous (fun w : ℂ => stretchFactor ε ‖w‖ • w) ∧
      Continuous (fun w : ℂ => shrinkFactor ε ‖w‖ • w) := by
  refine ⟨(?_ : Continuous fun w : ℂ => stretchFactor ε ‖w‖).smul continuous_id,
    (?_ : Continuous fun w : ℂ => shrinkFactor ε ‖w‖).smul continuous_id⟩
  · have h : Continuous fun r : ℝ => if r ≤ ε then ε⁻¹
        else if r ≤ 2 then (1 + (max r ε - ε) / (2 - ε)) / max r ε else 1 := by
      refine continuous_const.if_le (Continuous.if_le ?_ continuous_const continuous_id
        continuous_const ?_) continuous_id continuous_const fun r hr => ?_
      · exact ((continuous_const.add (((continuous_id.max continuous_const).sub
          continuous_const).div_const _))).div (continuous_id.max continuous_const)
          fun r => (lt_max_of_lt_right hε).ne'
      · intro r (hr : r = 2)
        rw [hr, max_eq_left hε2.le, div_self (by linarith)]; norm_num
      · have hr' : r = ε := hr
        rw [hr', if_pos hε2.le]; simp
    refine (Continuous.comp (g := stretchFactor ε) ?_ continuous_norm)
    refine h.congr fun r => ?_
    unfold stretchFactor
    split_ifs with h1 h2
    · rfl
    · rw [max_eq_left (not_le.1 h1).le]
    · rfl
  · have h : Continuous fun r : ℝ => if r ≤ 1 then ε
        else if r ≤ 2 then (ε + (max r 1 - 1) * (2 - ε)) / max r 1 else 1 := by
      refine continuous_const.if_le (Continuous.if_le ?_ continuous_const continuous_id
        continuous_const ?_) continuous_id continuous_const fun r hr => ?_
      · exact ((continuous_const.add (((continuous_id.max continuous_const).sub
          continuous_const).mul continuous_const))).div (continuous_id.max continuous_const)
          fun r => (lt_max_of_lt_right one_pos).ne'
      · intro r (hr : r = 2)
        rw [hr, max_eq_left one_le_two]; norm_num
      · have hr' : r = 1 := hr
        rw [hr', if_pos one_le_two]; simp
    refine (Continuous.comp (g := shrinkFactor ε) ?_ continuous_norm)
    refine h.congr fun r => ?_
    unfold shrinkFactor
    split_ifs with h1 h2
    · rfl
    · rw [max_eq_left (not_le.1 h1).le]
    · rfl

/-- The two stretches are inverse to each other and keep the radius beyond two. -/
theorem stretchFactor_spec {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (w : ℂ) :
    shrinkFactor ε ‖stretchFactor ε ‖w‖ • w‖ • (stretchFactor ε ‖w‖ • w) = w ∧
      stretchFactor ε ‖shrinkFactor ε ‖w‖ • w‖ • (shrinkFactor ε ‖w‖ • w) = w ∧
      (ε < ‖w‖ → ‖w‖ ≤ 2 → 1 < stretchFactor ε ‖w‖ * ‖w‖ ∧ stretchFactor ε ‖w‖ * ‖w‖ ≤ 2) := by
  set r := ‖w‖
  have hr : 0 ≤ r := norm_nonneg w
  have hd : 0 < 2 - ε := by linarith
  have hmid : ε < r → r ≤ 2 → 1 < 1 + (r - ε) / (2 - ε) ∧ 1 + (r - ε) / (2 - ε) ≤ 2 :=
    fun h h' => ⟨by linarith [div_pos (sub_pos.2 h) hd],
      by linarith [(div_le_one hd).2 (show r - ε ≤ 2 - ε by linarith)]⟩
  have hn1 : ‖stretchFactor ε r • w‖ = stretchFactor ε r * r := by
    rw [norm_smul, Real.norm_of_nonneg]
    unfold stretchFactor
    split_ifs with h1 h2
    · positivity
    · exact div_nonneg (by linarith [(hmid (not_le.1 h1) h2).1]) hr
    · exact zero_le_one
  have hn2 : ‖shrinkFactor ε r • w‖ = shrinkFactor ε r * r := by
    rw [norm_smul, Real.norm_of_nonneg]
    unfold shrinkFactor
    split_ifs with h1 h2
    · exact hε.le
    · exact div_nonneg (by nlinarith) hr
    · exact zero_le_one
  refine ⟨?_, ?_, fun h h' => ?_⟩
  · rw [hn1, smul_smul]
    conv_rhs => rw [← one_smul ℝ w]
    congr 1
    rcases le_or_gt r ε with h | h
    · simp only [stretchFactor, h, if_true, shrinkFactor]
      rw [if_pos (by rw [inv_mul_le_one₀ hε]; exact h), mul_inv_cancel₀ hε.ne']
    · rcases le_or_gt r 2 with h' | h'
      · obtain ⟨ha, hb⟩ := hmid h h'
        have hr0 : r ≠ 0 := by linarith
        simp only [stretchFactor, not_le.2 h, h', if_true, if_false, shrinkFactor,
          div_mul_cancel₀ _ hr0, not_le.2 ha, hb]
        field_simp
        ring
      · simp [stretchFactor, not_le.2 h, not_le.2 h', shrinkFactor,
          not_le.2 (show (1 : ℝ) < r by linarith)]
  · rw [hn2, smul_smul]
    conv_rhs => rw [← one_smul ℝ w]
    congr 1
    rcases le_or_gt r 1 with h | h
    · simp only [shrinkFactor, h, if_true, stretchFactor]
      rw [if_pos (by nlinarith), inv_mul_cancel₀ hε.ne']
    · rcases le_or_gt r 2 with h' | h'
      · have hr0 : r ≠ 0 := by linarith
        have ha : ε < ε + (r - 1) * (2 - ε) := by nlinarith
        have hb : ε + (r - 1) * (2 - ε) ≤ 2 := by nlinarith
        simp only [shrinkFactor, not_le.2 h, h', if_true, if_false, stretchFactor,
          div_mul_cancel₀ _ hr0, not_le.2 ha, hb]
        have hx : ε + (r - 1) * (2 - ε) ≠ 0 := by linarith
        field_simp
        ring
      · simp [shrinkFactor, not_le.2 h, not_le.2 h', stretchFactor,
          not_le.2 (show ε < r by linarith)]
  · have hr0 : r ≠ 0 := by linarith
    simp only [stretchFactor, not_le.2 h, h', if_true, if_false, div_mul_cancel₀ _ hr0]
    exact hmid h h'

/-- **Sweeping a punctured disc into the collar.** A homeomorphism of the plane fixed off the
disc of radius two, which keeps that disc, carries every point of it outside a given
neighbourhood of an inner point of the unit disc out of the unit disc. -/
theorem exists_homeomorph_sweep {w₀ : ℂ} (hw : ‖w₀‖ < 1) {U : Set ℂ} (hU : U ∈ nhds w₀) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ w, 2 ≤ ‖w‖ → h w = w) ∧ (∀ w, ‖w‖ ≤ 2 → ‖h w‖ ≤ 2) ∧
      ∀ w, ‖w‖ ≤ 2 → w ∉ U → 1 < ‖h w‖ := by
  have hn : ‖-w₀‖ < 1 := by rwa [norm_neg]
  let M : ℂ ≃ₜ ℂ :=
    { toFun := fadeMove w₀
      invFun := fadeMove (-w₀)
      left_inv := fun w => (fadeMove_spec hw w).2
      right_inv := fun w => by simpa using (fadeMove_spec hn w).2
      continuous_toFun := continuous_fadeMove hw
      continuous_invFun := continuous_fadeMove hn }
  have hU' : M '' U ∈ nhds (0 : ℂ) := by
    have h : M w₀ = 0 := by
      have hw1 : max ‖w₀‖ 1 = 1 := max_eq_right hw.le
      show fadeMove w₀ w₀ = 0
      norm_num [fadeMove, discMove, hw1]
    rw [← h]
    exact M.isOpenMap.image_mem_nhds hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU'
  set ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by linarith) one_half_pos
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  let R : ℂ ≃ₜ ℂ :=
    { toFun := fun w => stretchFactor ε ‖w‖ • w
      invFun := fun w => shrinkFactor ε ‖w‖ • w
      left_inv := fun w => (stretchFactor_spec hε hε1 w).1
      right_inv := fun w => (stretchFactor_spec hε hε1 w).2.1
      continuous_toFun := (continuous_stretchFactor hε (by linarith)).1
      continuous_invFun := (continuous_stretchFactor hε (by linarith)).2 }
  have hM : ∀ w, ‖w‖ ≤ 2 → ‖M w‖ ≤ 2 := fun w h =>
    (le_max_left _ 1).trans ((fadeMove_spec hw w).1.trans_le (max_le h one_le_two))
  have hR : ∀ w : ℂ, ε < ‖w‖ → ‖w‖ ≤ 2 → 1 < ‖R w‖ ∧ ‖R w‖ ≤ 2 := fun w h h' => by
    obtain ⟨h1, h2⟩ := (stretchFactor_spec hε hε1 w).2.2 h h'
    show 1 < ‖stretchFactor ε ‖w‖ • w‖ ∧ ‖stretchFactor ε ‖w‖ • w‖ ≤ 2
    rw [norm_smul, Real.norm_of_nonneg (by nlinarith [norm_nonneg w])]
    exact ⟨h1, h2⟩
  refine ⟨M.trans R, fun w h => ?_, fun w h => ?_, fun w h hwU => ?_⟩
  · have hw2 : max ‖w‖ 1 = ‖w‖ := max_eq_left (by linarith)
    show stretchFactor ε ‖fadeMove w₀ w‖ • fadeMove w₀ w = w
    have hMw : fadeMove w₀ w = w := by
      have hz : max (2 - ‖w‖) 0 = 0 := max_eq_right (by linarith)
      have hne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simp [fadeMove, discMove, hw2, hz]
      field_simp
    rw [hMw]
    rcases h.lt_or_eq with h2 | h2
    · simp [stretchFactor, not_le.2 (show ε < ‖w‖ by linarith), not_le.2 h2]
    · simp only [stretchFactor, not_le.2 (show ε < ‖w‖ by linarith), h2.ge, if_true, if_false]
      rw [← h2, div_self (show (2 : ℝ) - ε ≠ 0 by linarith)]
      norm_num
  · rcases le_or_gt ‖M w‖ ε with h1 | h1
    · show ‖stretchFactor ε ‖M w‖ • M w‖ ≤ 2
      simp only [stretchFactor, h1, if_true, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
      rw [inv_mul_le_iff₀ hε]; linarith
    · exact (hR _ h1 (hM w h)).2
  · refine (hR _ (not_le.1 fun h1 => hwU ?_) (hM w h)).1
    obtain ⟨u, hu, hue⟩ := hball (show M w ∈ Metric.ball (0 : ℂ) δ by
      rw [mem_ball_zero_iff]
      exact h1.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
    exact M.injective hue ▸ hu

end HandleCalculus.Gamma4

end
