/-
The lower half of a standard disc with holes is a cell.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut

/-!
# The lower half of a disc with holes

A homeomorphism of the plane which keeps the vertical lines pushes the upper half of a disc down,
so that the holes lie above its image.  Hence the lower half of a standard disc with holes lies in
an open disc in it, and the lowest points of the circles lie on the boundary of this disc.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_columnHomeo`: discs between graphs.
* `FurtherTheorems.MaximalMarkings.exists_lowerCell`: the lower half lies in a disc.
-/

open Metric Set Surface.Planar
open scoped Pointwise

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- **The upper boundary of a region between two graphs may be moved** by a homeomorphism of the
plane which keeps the vertical lines and the points on the lower boundary. -/
theorem exists_columnHomeo {c t : ℝ → ℝ} (hc : Continuous c) (ht : Continuous t)
    (h : ∀ x, |t x| < c x ∨ c x = 0 ∧ t x = 0) :
    ∃ (F : ℝ → ℝ → ℝ) (T : ℂ ≃ₜ ℂ), (∀ x, StrictMono (F x) ∧ F x (-c x) = -c x ∧ F x (c x) = t x) ∧
      ∀ z, T z = ⟨z.re, F z.re z.im⟩ := by
  let s : ℝ × ℝ → ℝ := fun p => max 0 (min 1 ((p.2 + c p.1) / (2 * c p.1)))
  let F : ℝ → ℝ → ℝ := fun x y => y - (c x - t x) * s (x, y)
  have hs : ∀ p, 0 ≤ s p ∧ s p ≤ 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hct : ∀ x, 0 ≤ c x - t x := fun x => by
    rcases h x with h | ⟨h, h'⟩
    · linarith [le_abs_self (t x)]
    · rw [h, h', sub_zero]
  have hmono : ∀ x, StrictMono (F x) := fun x y y' hy => by
    rcases h x with h | ⟨h, h'⟩
    · have hc0 : 0 < c x := (abs_nonneg _).trans_lt h
      have h1 : s (x, y') ≤ s (x, y) + (y' - y) / (2 * c x) := by
        have h2 : 0 ≤ (y' - y) / (2 * c x) := by have := sub_pos.2 hy; positivity
        refine max_le (add_nonneg (hs _).1 h2) ?_
        rcases le_total 1 ((y + c x) / (2 * c x)) with h3 | h3
        · have : 1 ≤ s (x, y) := le_max_of_le_right (le_min le_rfl h3)
          exact (min_le_left _ _).trans (by linarith)
        · have : (y + c x) / (2 * c x) ≤ s (x, y) := le_max_of_le_right (le_min h3 le_rfl)
          refine (min_le_right _ _).trans (le_trans (le_of_eq ?_) (add_le_add_left this _))
          ring
      have h2 : (c x - t x) * ((y' - y) / (2 * c x)) < y' - y := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [neg_abs_le (t x), sub_pos.2 hy]
      have h3 := mul_le_mul_of_nonneg_left h1 (hct x)
      simp only [F]
      linarith
    · simp only [F, h, h', sub_zero, zero_mul, hy]
  have hcont : Continuous fun p : ℝ × ℝ => F p.1 p.2 := by
    refine continuous_snd.sub (continuous_iff_continuousAt.2 fun p => ?_)
    have hd : Continuous fun p : ℝ × ℝ => c p.1 - t p.1 := by fun_prop
    rcases h p.1 with h | ⟨h, h'⟩
    · have hc0 : 2 * c p.1 ≠ 0 := by linarith [(abs_nonneg _).trans_lt h]
      refine hd.continuousAt.mul (continuousAt_const.max (continuousAt_const.min ?_))
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hc0
    · have h0 : c p.1 - t p.1 = 0 := by rw [h, h', sub_zero]
      have := hd.tendsto p
      rw [h0] at this
      rw [ContinuousAt, h0, zero_mul]
      exact squeeze_zero (fun q => mul_nonneg (hct _) (hs q).1)
        (fun q => mul_le_of_le_one_right (hct _) (hs q).2) this
  have hsurj : ∀ x, Function.Surjective (F x) := fun x => by
    have hx : Continuous (F x) := hcont.comp (Continuous.prodMk_right x)
    refine hx.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono (fun y => ?_)
        (Filter.tendsto_atTop_add_const_right _ (-(c x - t x)) Filter.tendsto_id)
      have := mul_le_of_le_one_right (hct x) (hs (x, y)).2
      simp only [F, id]
      linarith
    · refine Filter.tendsto_atBot_mono (fun y => ?_) Filter.tendsto_id
      exact sub_le_self _ (mul_nonneg (hct x) (hs (x, y)).1)
  obtain ⟨T, hT⟩ := Jordan.exists_homeomorph_of_bijective (k := fun z => ⟨z.re, F z.re z.im⟩)
    (Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
      (hcont.comp (Complex.continuous_re.prodMk Complex.continuous_im))))
    ⟨fun z w e => by
      obtain ⟨h1, h2⟩ := Complex.ext_iff.1 e
      dsimp only at h1 h2
      rw [h1] at h2
      exact Complex.ext h1 ((hmono _).injective h2), fun w => by
      obtain ⟨y, hy⟩ := hsurj w.re w.im
      exact ⟨⟨w.re, y⟩, Complex.ext rfl hy⟩⟩
  refine ⟨F, T, fun x => ⟨hmono x, ?_, ?_⟩, hT⟩
  · simp [F, s]
  · rcases h x with h | ⟨h, h'⟩
    · have hc0 : c x ≠ 0 := ((abs_nonneg _).trans_lt h).ne'
      simp only [F, s]
      rw [← two_mul, div_self (by simpa using hc0)]
      simp
    · simp [F, h, h']

/-- A function which is negative over the holes and positive elsewhere in the disc. -/
theorem exists_topGraph {R : ℝ} {a : Finset ℂ} (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) :
    ∃ t : ℝ → ℝ, Continuous t ∧ (∀ x, (∀ b ∈ a, 1 / 2 < |x - b.re|) → t x ≤ √(R ^ 2 - x ^ 2) / 2 ∧
      (0 < √(R ^ 2 - x ^ 2) → 0 < t x) ∧ 0 ≤ t x) ∧
      ∀ b ∈ a, ∀ x, |x - b.re| ≤ 1 / 2 → t x = -√(1 / 4 - (x - b.re) ^ 2) := by
  let P : ℝ → ℝ := fun x => ∏ b ∈ a, min 1 √((x - b.re) ^ 2 - 1 / 4)
  have hquarter : ∀ {y : ℝ}, |y| ≤ 1 / 2 ↔ y ^ 2 ≤ 1 / 4 := fun {y} => by
    rw [← sq_le_sq₀ (abs_nonneg y) (by norm_num), sq_abs]
    norm_num
  refine ⟨fun x => √(R ^ 2 - x ^ 2) / 2 * P x - ∑ b ∈ a, √(1 / 4 - (x - b.re) ^ 2), ?_,
    fun x hx => ?_, fun b hb x hx => ?_⟩
  · fun_prop
  · have hsum : ∑ b ∈ a, √(1 / 4 - (x - b.re) ^ 2) = 0 := Finset.sum_eq_zero fun b hb =>
      Real.sqrt_eq_zero_of_nonpos (by linarith [not_le.1 (mt hquarter.2 (hx b hb).not_ge)])
    have hP : 0 < P x := Finset.prod_pos fun b hb => lt_min one_pos
      (Real.sqrt_pos.2 (by linarith [not_le.1 (mt hquarter.2 (hx b hb).not_ge)]))
    have hP1 : P x ≤ 1 := Finset.prod_le_one (fun b _ => le_min zero_le_one (Real.sqrt_nonneg _))
      fun b _ => min_le_left _ _
    dsimp only
    rw [hsum, sub_zero]
    refine ⟨mul_le_of_le_one_right (by positivity) hP1, fun h => by positivity, by positivity⟩
  · have hP : P x = 0 := Finset.prod_eq_zero hb (by
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith [hquarter.1 hx])]
      exact min_eq_right zero_le_one)
    dsimp only
    rw [hP, mul_zero, zero_sub, neg_inj]
    refine Finset.sum_eq_single b (fun b' hb' hne => Real.sqrt_eq_zero_of_nonpos ?_) fun h =>
      absurd hb h
    have h1 : 1 < dist b' b := hd hb' hb hne
    rw [dist_eq_norm, ← Complex.re_add_im (b' - b), Complex.sub_im, (ha b hb).1, (ha b' hb').1,
      sub_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re] at h1
    have h2 := abs_sub_le b'.re x b.re
    rw [abs_sub_comm b'.re x] at h2
    linarith [not_le.1 (mt hquarter.2 (show 1 / 2 < |x - b'.re| by linarith).not_ge)]

/-- **The lower half of a disc with holes lies in a disc in it.** -/
theorem exists_lowerCell {R : ℝ} {a : Finset ℂ} (h : IsRowDisc R a) :
    ∃ T : ℂ ≃ₜ ℂ, T '' ball 0 1 ⊆ openHoledDisc R a ∧
      openHoledDisc R a ∩ {z | z.im ≤ 0} ⊆ T '' ball 0 1 ∧ vertices R a ⊆ T '' sphere 0 1 := by
  obtain ⟨hR, ha, hd⟩ := h
  obtain ⟨t, ht, hfar, hnear⟩ := exists_topGraph ha hd
  have hdisc : ∀ z : ℂ, ‖z‖ < R ↔ |z.im| < √(R ^ 2 - z.re ^ 2) := fun z => by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs, lt_sub_iff_add_lt', ← sq_lt_sq₀ (norm_nonneg _)
      (by linarith), Complex.sq_norm, Complex.normSq_apply, sq, sq z.re, sq z.im]
  have hcase : ∀ x : ℝ, (∀ b ∈ a, 1 / 2 < |x - b.re|) ∨ ∃ b ∈ a, |x - b.re| ≤ 1 / 2 := fun x => by
    by_cases h : ∃ b ∈ a, |x - b.re| ≤ 1 / 2
    exacts [Or.inr h, Or.inl (by simpa using h)]
  have hb : ∀ b ∈ a, (b.re : ℂ) = b ∧ |b.re| + 1 / 2 < R := fun b hb => by
    have h := Complex.ext (z := (b.re : ℂ)) (w := b) rfl (ha b hb).1.symm
    exact ⟨h, by rw [← Real.norm_eq_abs, ← Complex.norm_real, h]; exact (ha b hb).2⟩
  obtain ⟨F, T, hF, hT⟩ := exists_columnHomeo (c := fun x => √(R ^ 2 - x ^ 2)) (by fun_prop) ht
    fun x => by
      rcases hcase x with h | ⟨b, hba, h⟩
      · obtain ⟨h1, h2, h3⟩ := hfar x h
        rcases (Real.sqrt_nonneg (R ^ 2 - x ^ 2)).eq_or_lt with h0 | h0
        · exact Or.inr ⟨h0.symm, by linarith⟩
        · exact Or.inl (by rw [abs_of_nonneg h3]; linarith)
      · refine Or.inl ?_
        rw [hnear b hba x h, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_lt_sqrt ?_ ?_
        · rw [sub_nonneg, ← sq_abs]
          nlinarith [abs_nonneg (x - b.re)]
        · have h1 := (hb b hba).2
          have h2 := neg_abs_le (b.re * (x - b.re))
          rw [abs_mul] at h2
          nlinarith [abs_nonneg b.re, sq_abs b.re, le_abs_self (b.re * (x - b.re)),
            abs_mul b.re (x - b.re), mul_le_mul_of_nonneg_left h (abs_nonneg b.re)]
  have hball : ∀ z, z ∈ ball (0 : ℂ) R ↔
      -√(R ^ 2 - (T z).re ^ 2) < (T z).im ∧ (T z).im < t (T z).re := fun z => by
    obtain ⟨h1, h2, h3⟩ := hF z.re
    rw [mem_ball_zero_iff, hdisc, abs_lt, hT]
    exact and_congr (h1.lt_iff_lt.symm.trans (by rw [h2])) (h1.lt_iff_lt.symm.trans (by rw [h3]))
  have hR0 : R ≠ 0 := by linarith
  have hscale : ∀ A : Set ℂ, (Homeomorph.smulOfNeZero R hR0).trans T '' A = T '' (R • A) :=
    fun A => image_comp T (R • ·) A
  have hle : ∀ w : ℂ, ∀ b ∈ a, |w.re - b.re| ≤ 1 / 2 → (1 / 2 < ‖w - b‖ ↔
      √(1 / 4 - (w.re - b.re) ^ 2) < |w.im|) := fun w b hba h => by
    have h0 := abs_nonneg (w.re - b.re)
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (by rw [← sq_abs]; nlinarith),
      ← sq_lt_sq₀ (by norm_num) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, (ha b hba).1, sub_zero, sub_lt_iff_lt_add']
    norm_num [sq]
  refine ⟨(Homeomorph.smulOfNeZero R hR0).trans T, ?_, ?_, ?_⟩
  · rw [hscale, smul_unitBall hR0, Real.norm_of_nonneg (by linarith)]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := (hball z).1 hz
    generalize T z = w at h1 h2
    refine mem_openHoledDisc_iff.2 ⟨(hdisc w).2 (abs_lt.2 ⟨h1, h2.trans_le ?_⟩), fun b hba => ?_⟩
    · rcases hcase w.re with h | ⟨b, hba, h⟩
      · linarith [(hfar _ h).1, Real.sqrt_nonneg (R ^ 2 - w.re ^ 2)]
      · linarith [hnear b hba _ h, Real.sqrt_nonneg (R ^ 2 - w.re ^ 2),
          Real.sqrt_nonneg (1 / 4 - (w.re - b.re) ^ 2)]
    · rcases lt_or_ge (1 / 2) |w.re - b.re| with h | h
      · exact h.trans_le (Complex.abs_re_le_norm (w - b))
      · rw [hle w b hba h]
        rw [hnear b hba _ h] at h2
        exact lt_abs.2 (Or.inr (lt_neg_of_lt_neg h2))
  · rw [hscale, smul_unitBall hR0, Real.norm_of_nonneg (by linarith)]
    rintro w ⟨hw, him⟩
    obtain ⟨h1, h2⟩ := mem_openHoledDisc_iff.1 hw
    refine ⟨T.symm w, (hball _).2 ?_, T.apply_symm_apply w⟩
    rw [T.apply_symm_apply]
    refine ⟨(abs_lt.1 ((hdisc w).1 h1)).1, ?_⟩
    have him : w.im ≤ 0 := him
    rcases hcase w.re with h | ⟨b, hba, h⟩
    · exact him.trans_lt ((hfar _ h).2.1 ((abs_nonneg _).trans_lt ((hdisc w).1 h1)))
    · have := (hle w b hba h).1 (h2 b hba)
      rw [abs_of_nonpos him] at this
      rw [hnear b hba _ h]
      exact lt_neg_of_lt_neg this
  · rw [hscale, smul_sphere' hR0, smul_zero, mul_one, Real.norm_of_nonneg (by linarith)]
    rintro _ (rfl | ⟨b, hba, rfl⟩)
    · refine ⟨-R * Complex.I, by simp; linarith, ?_⟩
      have := (hF 0).2.1
      rw [sq 0, mul_zero, sub_zero, Real.sqrt_sq (by linarith)] at this
      rw [hT]
      exact Complex.ext (by simp) (by simpa using this)
    · refine ⟨⟨b.re, √(R ^ 2 - b.re ^ 2)⟩, ?_, ?_⟩
      · have := (hb b hba).2
        rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt,
          add_sub_cancel, Real.sqrt_sq (by linarith)]
        rw [sub_nonneg, ← sq_abs b.re]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      · rw [hT]
        refine Complex.ext (by simp) ?_
        rw [(hF b.re).2.2, hnear b hba _ (by simp), sub_self, zero_pow two_ne_zero, sub_zero,
          show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simp [(ha b hba).1]

end FurtherTheorems.MaximalMarkings
