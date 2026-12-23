/-
The complement of two strands is retracted to a region of finite size.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MeanFactor
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRegion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Retractions to the region off two strands

The complement of the strands over `i` and `-i` is exhausted by the regions where `strandHeight c`
is positive.  It can be moved into such a region, and a smaller region stays as it is.

## Main results

* `FurtherProofs.PropertyP.exists_strandRetraction`
-/

open scoped ContDiff
open Set Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- The smallest of the factors of the profile. -/
private def plainHeight (c : ℝ) (z : ℂ) : ℝ :=
  min (c⁻¹ - ‖z‖ ^ 2) (min (‖z - I‖ ^ 2 - c) (‖z + I‖ ^ 2 - c))

private theorem plainHeight_eq (c : ℝ) (z : ℂ) {w : ℂ} (hw : w = I ∨ w = -I) :
    plainHeight c z = min (c⁻¹ - ‖z‖ ^ 2) (min (‖z - w‖ ^ 2 - c) (‖z + w‖ ^ 2 - c)) := by
  rcases hw with rfl | rfl
  · rfl
  · rw [plainHeight, min_comm (‖z - I‖ ^ 2 - c), sub_neg_eq_add, ← sub_eq_add_neg]

private theorem exists_norm_eq (z : ℂ) {w : ℂ} (hw : w = I ∨ w = -I) : ∃ y : ℝ, y ^ 2 ≤ ‖z‖ ^ 2 ∧
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * y + 1 ∧ ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * y + 1 := by
  have h1 : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    nlinarith [mul_self_nonneg z.re]
  rcases hw with rfl | rfl
  · refine ⟨z.im, h1, ?_, ?_⟩ <;>
      (simp only [Complex.sq_norm, normSq_apply]; simp; ring)
  · refine ⟨-z.im, by rwa [neg_sq], ?_, ?_⟩ <;>
      (simp only [Complex.sq_norm, normSq_apply]; simp; ring)

/-- Near one of the two points one is not near the other one. -/
private theorem near_point {z w : ℂ} (hw : w = I ∨ w = -I) (h : ‖z - w‖ ^ 2 < 1 / 8) :
    1 < ‖z + w‖ ^ 2 ∧ ‖z‖ ^ 2 < 3 := by
  obtain ⟨y, h1, h2, h3⟩ := exists_norm_eq z hw
  constructor <;> nlinarith [sq_nonneg (y - 1)]

private theorem far_point {z w : ℂ} (hw : w = I ∨ w = -I) (h : 15 < ‖z‖ ^ 2) :
    1 < ‖z - w‖ ^ 2 := by
  obtain ⟨y, h1, h2, h3⟩ := exists_norm_eq z hw
  nlinarith [sq_nonneg (y - 2)]

/-- **The plane without two points is moved to a disc with two holes.** -/
private theorem exists_planeRetraction {c ε : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 64) : ∃ θ : ℝ → ℂ → ℂ,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => θ p.1 p.2) (univ ×ˢ {z | z ≠ I ∧ z ≠ -I}) ∧
      (∀ s ≤ 0, ∀ z, θ s z = z) ∧ (∀ s z, 2 * ε ≤ plainHeight c z → θ s z = z) ∧
      ∀ z, z ≠ I ∧ z ≠ -I → (∀ s, θ s z ≠ I ∧ θ s z ≠ -I) ∧ ε ≤ plainHeight c (θ 1 z) ∧
        (plainHeight c z < 2 * ε → plainHeight c (θ 1 z) < 2 * ε) := by
  let κ (s u : ℝ) : ℝ := Real.smoothTransition s * Real.smoothTransition (2 - u / ε)
  have hκ (s u : ℝ) : κ s u ∈ Icc 0 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have hκ0 {s u : ℝ} (hu : 2 * ε ≤ u) : κ s u = 0 := by
    have h1 : 2 ≤ u / ε := (le_div_iff₀ hε).2 hu
    simp only [κ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h1), mul_zero]
  have hκ1 {u : ℝ} (hu : u ≤ ε) : κ 1 u = 1 := by
    have h1 : u / ε ≤ 1 := (div_le_one hε).2 hu
    simp only [κ, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - u / ε by linarith), mul_one]
  have hc1 : 16 ≤ c⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc]
    linarith
  let k₀ (s : ℝ) (z : ℂ) : ℝ := meanFactor (κ s (c⁻¹ - ‖z‖ ^ 2)) (‖z‖ ^ 2) (c⁻¹ - ε)
  let k₁ (s : ℝ) (w z : ℂ) : ℝ := meanFactor (κ s (‖z - w‖ ^ 2 - c)) (‖z - w‖ ^ 2) (c + ε)
  have hk₀ {s : ℝ} {z : ℂ} (h : 2 * ε ≤ c⁻¹ - ‖z‖ ^ 2) : k₀ s z = 1 := by
    simp only [k₀, hκ0 h, meanFactor_zero]
  have hk₁ {s : ℝ} {w z : ℂ} (h : 2 * ε ≤ ‖z - w‖ ^ 2 - c) : k₁ s w z = 1 := by
    simp only [k₁, hκ0 h, meanFactor_zero]
  let θ (s : ℝ) (z : ℂ) : ℂ :=
    z + ((k₀ s z - 1 : ℝ) * z + (k₁ s I z - 1 : ℝ) * (z - I) + (k₁ s (-I) z - 1 : ℝ) * (z - -I))
  -- the three parts in which something is moved
  have hI {s : ℝ} {z w : ℂ} (hw : w = I ∨ w = -I) (h : ‖z - w‖ ^ 2 - c < 2 * ε) :
      θ s z - w = k₁ s w z * (z - w) := by
    obtain ⟨h1, h2⟩ := near_point hw (by linarith : ‖z - w‖ ^ 2 < 1 / 8)
    have h3 : k₀ s z = 1 := hk₀ (by linarith)
    have h4 : k₁ s (-w) z = 1 := hk₁ (by rw [sub_neg_eq_add]; linarith)
    rcases hw with rfl | rfl
    · simp only [θ, h3, h4, sub_self, ofReal_zero, zero_mul, zero_add, add_zero]
      push_cast
      ring
    · rw [neg_neg] at h4
      simp only [θ, h3, h4, sub_self, ofReal_zero, zero_mul, zero_add]
      push_cast
      ring
  have h0 {s : ℝ} {z : ℂ} (h : c⁻¹ - ‖z‖ ^ 2 < 2 * ε) : θ s z = k₀ s z * z := by
    have h1 (w : ℂ) (hw : w = I ∨ w = -I) : k₁ s w z = 1 :=
      hk₁ (by linarith [far_point hw (by linarith : 15 < ‖z‖ ^ 2)])
    simp only [θ, h1 I (.inl rfl), h1 (-I) (.inr rfl), sub_self, ofReal_zero, zero_mul, add_zero]
    push_cast
    ring
  have hθ {s : ℝ} {z : ℂ} (h : 2 * ε ≤ plainHeight c z) : θ s z = z := by
    obtain ⟨h1, h2⟩ := le_min_iff.1 h
    obtain ⟨h2, h3⟩ := le_min_iff.1 h2
    simp only [θ, hk₀ h1, hk₁ h2, hk₁ (w := -I) (by rwa [sub_neg_eq_add])]
    simp
  refine ⟨θ, fun p hp => ContDiffAt.contDiffWithinAt ?_, fun s hs z => ?_, fun s z => hθ,
    fun z hz => ?_⟩
  · have h1 {u : ℝ × ℂ → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun p => κ p.1 (u p) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (hu.div_const ε)))
    have h2 (w : ℂ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2 - w‖ ^ 2 :=
      (contDiff_snd.sub contDiff_const).norm_sq ℝ
    have h3 (w : ℂ) (hw : p.2 ≠ w) : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => k₁ p.1 w p.2) p :=
      contDiffAt_meanFactor (hκ _ _) (by positivity) (sq_nonneg _)
        (.inr (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hw)) 2))
        (h1 ((h2 w).sub contDiff_const)).contDiffAt (h2 w).contDiffAt contDiffAt_const
    have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => k₀ p.1 p.2) p := by
      have h5 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖p.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
      refine contDiffAt_meanFactor (hκ _ _) (by linarith) (sq_nonneg _) ?_
        (h1 (contDiff_const.sub h5)).contDiffAt h5.contDiffAt contDiffAt_const
      rcases eq_or_ne p.2 0 with h6 | h6
      · refine .inl ?_
        rw [hκ0 (by rw [h6]; simp; linarith)]
        exact one_pos
      · exact .inr (pow_pos (norm_pos_iff.2 h6) 2)
    have h5 {f : ℝ × ℂ → ℝ} (hf : ContDiffAt ℝ ∞ f p) (w : ℂ) :
        ContDiffAt ℝ ∞ (fun p => ((f p - 1 : ℝ) : ℂ) * (p.2 - w)) p :=
      (ofRealCLM.contDiff.contDiffAt.comp p (hf.sub contDiffAt_const)).mul
        (contDiffAt_snd.sub contDiffAt_const)
    have h6 := h5 h4 0
    simp only [sub_zero] at h6
    exact contDiffAt_snd.add ((h6.add (h5 (h3 I hp.2.1) I)).add (h5 (h3 (-I) hp.2.2) (-I)))
  · have h1 (u : ℝ) : κ s u = 0 := by
      simp only [κ, Real.smoothTransition.zero_of_nonpos hs, zero_mul]
    simp [θ, k₀, k₁, h1]
  · have hB (w : ℂ) (hw : w = I ∨ w = -I) (h : ‖z - w‖ ^ 2 - c < 2 * ε) :
        (∀ s, θ s z ≠ I ∧ θ s z ≠ -I) ∧ ε ≤ plainHeight c (θ 1 z) ∧
          (plainHeight c z < 2 * ε → plainHeight c (θ 1 z) < 2 * ε) := by
      have hzw : 0 < ‖z - w‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2
        (hw.elim (fun h => h ▸ hz.1) fun h => h ▸ hz.2))) 2
      have h1 (s : ℝ) : ‖θ s z - w‖ ^ 2 = k₁ s w z ^ 2 * ‖z - w‖ ^ 2 := by
        rw [hI hw h, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      have h2 (s : ℝ) := mem_uIcc.1 (meanFactor_sq_mul_mem (hκ s (‖z - w‖ ^ 2 - c))
        (by positivity : 0 < c + ε) hzw.le (.inr hzw))
      have h3 (s : ℝ) : 0 < ‖θ s z - w‖ ^ 2 ∧ ‖θ s z - w‖ ^ 2 < c + 2 * ε := by
        rw [h1]
        rcases h2 s with h3 | h3 <;> constructor <;> linarith [h3.1, h3.2]
      have h4 (s : ℝ) := near_point hw (by linarith [(h3 s).2] : ‖θ s z - w‖ ^ 2 < 1 / 8)
      have h5 : ε ≤ ‖θ 1 z - w‖ ^ 2 - c := by
        rcases le_or_gt (‖z - w‖ ^ 2 - c) ε with h5 | h5
        · have h6 := meanFactor_one_sq_mul (by positivity : 0 < c + ε) hzw
          rw [h1]
          simp only [k₁, hκ1 h5, h6]
          linarith
        · rw [h1]
          rcases h2 1 with h6 | h6 <;> linarith [h6.1, h6.2]
      refine ⟨fun s => ?_, ?_, fun _ => ?_⟩
      · have h6 : θ s z ≠ w := fun h6 => by simpa [h6] using (h3 s).1
        have h7 : θ s z ≠ -w := fun h7 => by simpa [h7] using (zero_lt_one.trans (h4 s).1)
        rcases hw with rfl | rfl
        exacts [⟨h6, h7⟩, ⟨by rwa [neg_neg] at h7, h6⟩]
      · rw [plainHeight_eq c _ hw]
        exact le_min (by linarith [(h4 1).2]) (le_min h5 (by linarith [(h4 1).1]))
      · rw [plainHeight_eq c _ hw]
        exact min_lt_iff.2 (.inr (min_lt_iff.2 (.inl (by linarith [(h3 1).2]))))
    rcases le_or_gt (2 * ε) (plainHeight c z) with h | h
    · exact ⟨fun s => (hθ h).symm ▸ hz, (hθ h).symm ▸ (by linarith), fun h1 => (h1.not_ge h).elim⟩
    rcases min_lt_iff.1 h with h | h
    · have hz1 : 0 < ‖z‖ ^ 2 := by linarith
      have h1 (s : ℝ) : ‖θ s z‖ ^ 2 = k₀ s z ^ 2 * ‖z‖ ^ 2 := by
        rw [h0 h, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      have h2 (s : ℝ) := mem_uIcc.1 (meanFactor_sq_mul_mem (hκ s (c⁻¹ - ‖z‖ ^ 2))
        (by linarith : 0 < c⁻¹ - ε) hz1.le (.inr hz1))
      have h3 (s : ℝ) : c⁻¹ - ‖θ s z‖ ^ 2 < 2 * ε := by
        rw [h1]
        rcases h2 s with h3 | h3 <;> linarith [h3.1, h3.2]
      have h4 (s : ℝ) (w : ℂ) (hw : w = I ∨ w = -I) :=
        far_point hw (by linarith [h3 s] : 15 < ‖θ s z‖ ^ 2)
      have h5 : ε ≤ c⁻¹ - ‖θ 1 z‖ ^ 2 := by
        rcases le_or_gt (c⁻¹ - ‖z‖ ^ 2) ε with h5 | h5
        · have h6 := meanFactor_one_sq_mul (by linarith : 0 < c⁻¹ - ε) hz1
          rw [h1]
          simp only [k₀, hκ1 h5, h6]
          linarith
        · rw [h1]
          rcases h2 1 with h6 | h6 <;> linarith [h6.1, h6.2]
      have h6 (s : ℝ) (w : ℂ) (hw : w = I ∨ w = -I) : θ s z ≠ w := fun h6 => by
        simpa [h6] using (zero_lt_one.trans (h4 s w hw))
      refine ⟨fun s => ⟨h6 s I (.inl rfl), h6 s (-I) (.inr rfl)⟩, le_min h5 (le_min ?_ ?_),
        fun _ => min_lt_iff.2 (.inl (h3 1))⟩
      · linarith [h4 1 I (.inl rfl)]
      · have h7 := h4 1 (-I) (.inr rfl)
        rw [sub_neg_eq_add] at h7
        linarith
    · rcases min_lt_iff.1 h with h | h
      · exact hB I (.inl rfl) h
      · exact hB (-I) (.inr rfl) (by rwa [sub_neg_eq_add])

/-- Near the boundary of the disc with two holes the region is thin. -/
private theorem exists_strandProfile_lt {c r : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) (hr : 0 < r) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 / 64 ∧ (∀ z, plainHeight c z < 2 * ε → strandProfile c z < r) ∧
      ∀ z, ε ≤ plainHeight c z → ε ^ 3 ≤ strandProfile c z := by
  set M := c⁻¹ with hM
  have hM1 : 16 ≤ M := by
    rw [hM, le_inv_comm₀ (by norm_num) hc]
    linarith
  have hM0 : 0 < M := by linarith
  set ε := min (1 / 64) (r / (32 * M ^ 3)) with hε
  have hε1 : ε ≤ 1 / 64 := min_le_left _ _
  have hε0 : 0 < ε := by positivity
  have hε2 : 32 * M ^ 3 * ε ≤ r := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hp (z : ℂ) {w : ℂ} (hw : w = I ∨ w = -I) : strandProfile c z =
      M * ((M - ‖z‖ ^ 2) * ((‖z - w‖ ^ 2 - c) * (‖z + w‖ ^ 2 - c))) := by
    rcases hw with rfl | rfl
    · rfl
    · rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm (‖z + I‖ ^ 2 - c)]
      rfl
  have key {u x y : ℝ} (hu : u < 2 * ε) (hx : 0 < x) (hy : 0 < y)
      (h : 0 < u → x ≤ 4 * M ∧ y ≤ 4 * M) : M * (u * (x * y)) < r := by
    rcases le_or_gt u 0 with h1 | h1
    · exact (mul_nonpos_of_nonneg_of_nonpos hM0.le
        (mul_nonpos_of_nonpos_of_nonneg h1 (by positivity))).trans_lt hr
    · obtain ⟨h2, h3⟩ := h h1
      have h4 : x * y ≤ 4 * M * (4 * M) := mul_le_mul h2 h3 hy.le (by positivity)
      calc M * (u * (x * y)) ≤ M * (u * (4 * M * (4 * M))) := by gcongr
        _ < M * (2 * ε * (4 * M * (4 * M))) := by gcongr
        _ = 32 * M ^ 3 * ε := by ring
        _ ≤ r := hε2
  have hB (z w : ℂ) (hw : w = I ∨ w = -I) (h : ‖z - w‖ ^ 2 - c < 2 * ε) :
      strandProfile c z < r := by
    obtain ⟨h1, h2⟩ := near_point hw (by linarith : ‖z - w‖ ^ 2 < 1 / 8)
    obtain ⟨y, h3, -, h4⟩ := exists_norm_eq z hw
    rw [hp z hw, mul_left_comm (M - ‖z‖ ^ 2)]
    exact key h (by linarith) (by linarith) fun _ =>
      ⟨by linarith [sq_nonneg ‖z‖], by nlinarith [sq_nonneg (y - 1)]⟩
  refine ⟨ε, hε0, hε1, fun z hz => ?_, fun z hz => ?_⟩
  · rcases min_lt_iff.1 hz with h | h
    · have h1 := far_point (w := I) (.inl rfl) (by linarith : 15 < ‖z‖ ^ 2)
      have h2 := far_point (w := -I) (.inr rfl) (by linarith : 15 < ‖z‖ ^ 2)
      rw [sub_neg_eq_add] at h2
      obtain ⟨y, h3, h4, h5⟩ := exists_norm_eq z (w := I) (.inl rfl)
      exact key h (by linarith) (by linarith) fun _ =>
        ⟨by nlinarith [sq_nonneg (y + 1)], by nlinarith [sq_nonneg (y - 1)]⟩
    · rcases min_lt_iff.1 h with h | h
      · exact hB z I (.inl rfl) h
      · exact hB z (-I) (.inr rfl) (by rwa [sub_neg_eq_add])
  · obtain ⟨h1, h2⟩ := le_min_iff.1 hz
    obtain ⟨h2, h3⟩ := le_min_iff.1 h2
    have h4 : ε * (ε * ε) ≤ (M - ‖z‖ ^ 2) * ((‖z - I‖ ^ 2 - c) * (‖z + I‖ ^ 2 - c)) :=
      mul_le_mul h1 (mul_le_mul h2 h3 hε0.le (hε0.le.trans h2)) (by positivity) (hε0.le.trans h1)
    calc ε ^ 3 = ε * (ε * ε) := by ring
      _ ≤ _ := h4
      _ ≤ _ := le_mul_of_one_le_left ((by positivity : 0 ≤ ε * (ε * ε)).trans h4) (by linarith)

/-- **The complement of two strands is moved to the region**, and the inner part of the region is
fixed. -/
theorem exists_strandRetraction {c r : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16) (hr : 0 < r) :
    ∃ h : ℝ → ℝ × ℂ → ℝ × ℂ,
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => h p.1 p.2) (univ ×ˢ {p | p.2 ≠ I ∧ p.2 ≠ -I}) ∧
      (∀ s ≤ 0, ∀ p, h s p = p) ∧ (∀ s p, r ≤ strandHeight c p → h s p = p) ∧
      ∀ p : ℝ × ℂ, p.2 ≠ I ∧ p.2 ≠ -I → (∀ s, (h s p).2 ≠ I ∧ (h s p).2 ≠ -I) ∧
        0 < strandHeight c (h 1 p) ∧ (strandHeight c p < r → strandHeight c (h 1 p) < r) := by
  obtain ⟨ε, hε, hε', h1, h2⟩ := exists_strandProfile_lt hc hc' hr
  obtain ⟨θ, hθ, hθ0, hθ1, hθ2⟩ := exists_planeRetraction hc hc' hε hε'
  set δ := min (ε ^ 3) r / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : 2 * δ ≤ ε ^ 3 := by linarith [min_le_left (ε ^ 3) r]
  have hδ2 : 2 * δ ≤ r := by linarith [min_le_right (ε ^ 3) r]
  let P (z : ℂ) : ℝ := strandProfile c (θ 1 z)
  have hP {z : ℂ} (hz : z ≠ I ∧ z ≠ -I) : 2 * δ ≤ P z := hδ1.trans (h2 _ (hθ2 z hz).2.1)
  let κ (s : ℝ) (p : ℝ × ℂ) : ℝ := Real.smoothTransition s *
    Real.smoothTransition ((p.1 ^ 2 - P p.2 + r) / (r - δ))
  have hκ (s : ℝ) (p : ℝ × ℂ) : κ s p ∈ Icc 0 1 := ⟨mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have hκ0 {s : ℝ} {p : ℝ × ℂ} (hz : p.2 ≠ I ∧ p.2 ≠ -I) : κ s p < 1 ∨ 0 < p.1 ^ 2 := by
    rcases (sq_nonneg p.1).eq_or_lt with h3 | h3
    · refine .inl (mul_lt_one_of_nonneg_of_lt_one_right (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.lt_one_of_lt_one ?_))
      rw [div_lt_one (by linarith), ← h3]
      linarith [hP hz]
    · exact .inr h3
  let ξ (s : ℝ) (p : ℝ × ℂ) : ℝ := meanFactor (κ s p) (p.1 ^ 2) (P p.2 - δ) * p.1
  refine ⟨fun s p => (ξ s p, θ s p.2), ?_, fun s hs p => ?_, fun s p hp => ?_, fun p hp => ?_⟩
  · have hO : IsOpen {z : ℂ | z ≠ I ∧ z ≠ -I} := isOpen_ne.inter isOpen_ne
    rintro ⟨s, p⟩ ⟨-, hp⟩
    have h3 (s : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => θ p.1 p.2) (s, p.2) :=
      hθ.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨trivial, hp⟩)
    have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => P q.2.2) (s, p) :=
      (contDiff_strandProfile c).contDiffAt.comp (s, p) (ContDiffAt.comp (s, p)
        (f := fun q : ℝ × (ℝ × ℂ) => ((1 : ℝ), q.2.2)) (h3 1)
          (contDiffAt_const.prodMk contDiffAt_snd.snd))
    have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => q.2.1 ^ 2) (s, p) := contDiffAt_snd.fst.pow 2
    have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => κ q.1 q.2) (s, p) :=
      (Real.smoothTransition.contDiffAt.comp (s, p) contDiffAt_fst).mul
        (Real.smoothTransition.contDiffAt.comp (s, p)
          (((h5.sub h4).add contDiffAt_const).div_const _))
    have h8 : 0 < P p.2 - δ := by linarith [hP hp]
    have h7 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) =>
        meanFactor (κ q.1 q.2) (q.2.1 ^ 2) (P q.2.2 - δ)) (s, p) :=
      contDiffAt_meanFactor (hκ s p) h8 (sq_nonneg _) (hκ0 hp) h6 h5 (h4.sub contDiffAt_const)
    exact ((h7.mul contDiffAt_snd.fst).prodMk (ContDiffAt.comp (s, p)
      (f := fun q : ℝ × (ℝ × ℂ) => (q.1, q.2.2)) (h3 s)
        (contDiffAt_fst.prodMk contDiffAt_snd.snd))).contDiffWithinAt
  · have h3 : κ s p = 0 := by simp only [κ, Real.smoothTransition.zero_of_nonpos hs, zero_mul]
    simp only [ξ, h3, meanFactor_zero, one_mul, hθ0 s hs]
  · have h3 : r ≤ strandProfile c p.2 := hp.trans (sub_le_self _ (sq_nonneg _))
    have h4 : 2 * ε ≤ plainHeight c p.2 := not_lt.1 fun h => (h1 _ h).not_ge h3
    have h5 : κ s p = 0 := by
      have h6 : P p.2 = strandProfile c p.2 := congrArg (strandProfile c) (hθ1 1 _ h4)
      rw [strandHeight] at hp
      simp only [κ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith : p.1 ^ 2 - P p.2 + r ≤ 0) (by linarith : 0 ≤ r - δ)), mul_zero]
    simp only [ξ, h5, meanFactor_zero, one_mul, hθ1 s _ h4]
  · refine ⟨(hθ2 _ hp).1, ?_⟩
    have h3 := hP hp
    have h4 := mem_uIcc.1 (meanFactor_sq_mul_mem (hκ 1 p) (by linarith : 0 < P p.2 - δ)
      (sq_nonneg p.1) (hκ0 hp))
    have h5 : strandHeight c (ξ 1 p, θ 1 p.2) =
        P p.2 - meanFactor (κ 1 p) (p.1 ^ 2) (P p.2 - δ) ^ 2 * p.1 ^ 2 := by
      rw [← mul_pow]
      rfl
    rw [h5]
    rcases le_or_gt (p.1 ^ 2) (P p.2 - δ) with h6 | h6
    · have h7 : strandHeight c p < r → P p.2 - p.1 ^ 2 < r := fun h7 => by
        rcases le_or_gt (2 * ε) (plainHeight c p.2) with h8 | h8
        · have h9 : P p.2 = strandProfile c p.2 := congrArg (strandProfile c) (hθ1 1 _ h8)
          rwa [h9]
        · have h9 : P p.2 < r := h1 _ ((hθ2 _ hp).2.2 h8)
          linarith [sq_nonneg p.1]
      refine ⟨?_, fun h8 => lt_of_le_of_lt ?_ (h7 h8)⟩ <;> rcases h4 with h4 | h4 <;>
        linarith [h4.1, h4.2]
    · have h7 : κ 1 p = 1 := by
        simp only [κ, Real.smoothTransition.one_of_one_le le_rfl, one_mul]
        exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
      rw [h7, meanFactor_one_sq_mul (by linarith) (by linarith), sub_sub_cancel]
      exact ⟨hδ0, fun _ => by linarith⟩

end FurtherProofs.PropertyP
