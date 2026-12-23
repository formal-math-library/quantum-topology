/-
The collar of a level curve under the chord and inside the circle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ChordModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.Schoenflies.Smooth.Presented
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Level curves between a circle and a chord

The product of the saturated squared distance to the circle and of the height under the chord
decreases strictly along the rays of the plane where its value is small and positive, so its small
levels are graphs over the directions and have collars in which it is the second coordinate.

## Main definitions and results

* `FloerAnalysis.MOV.ChordDisc.modelHeight`: the product.
* `FloerAnalysis.MOV.ChordDisc.modelHeight_strictAnti`: it decreases along rays.
* `FloerAnalysis.MOV.ChordDisc.exists_levelCollar`: the collar.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.ChordDisc

open _root_.FloerAnalysis.MOV

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

/-- The saturated squared distance to the circle at scale `τ / 2`. -/
def circleHeight (τ : ℝ) (p : E3) : ℝ :=
  saturate (‖tubeVec p‖ ^ 2 / (τ / 2) ^ 2)

/-- The product of the two heights. -/
def modelHeight (τ s : ℝ) (p : E3) : ℝ :=
  circleHeight τ p * chordHeight s (p 1)

/-- The point at distance `r` from the axis over the direction of `w`, with offset
`κ (‖w‖ - 1)` from the plane. -/
def rayPoint (κ : ℝ) (q : ℂ × ℝ) : E3 :=
  !₂[q.2 / ‖q.1‖ * q.1.re, q.2 / ‖q.1‖ * q.1.im, κ * (‖q.1‖ - 1)]

theorem norm_sq_tubeVec (p : E3) :
    ‖tubeVec p‖ ^ 2 = (1 - √(p 0 ^ 2 + p 1 ^ 2)) ^ 2 + p 2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [tubeVec]
  ring

theorem saturate_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ saturate t :=
  ((saturate_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.le).trans (saturate_monotone ht)

/-- A saturated value below one half is exceeded at every larger point. -/
theorem saturate_lt_saturate {a b : ℝ} (ha : saturate a < 1 / 2) (hab : a < b) :
    saturate a < saturate b := by
  have ha' : a < 1 / 2 := not_le.1 fun h =>
    absurd ((saturate_of_le le_rfl).symm.le.trans (saturate_monotone h)) (not_le.2 ha)
  rcases le_total b (1 / 2) with h | h
  · rw [saturate_of_le ha'.le, saturate_of_le h]; exact hab
  · exact ha.trans_le ((saturate_of_le le_rfl).symm.le.trans (saturate_monotone h))

theorem circleHeight_nonneg (τ : ℝ) (p : E3) : 0 ≤ circleHeight τ p :=
  saturate_nonneg (by positivity)

theorem circleHeight_le {τ : ℝ} {p : E3} {t : ℝ} (h : ‖tubeVec p‖ ^ 2 / (τ / 2) ^ 2 ≤ t)
    (ht : t ≤ 1 / 2) : circleHeight τ p ≤ t :=
  (saturate_monotone h).trans_eq (saturate_of_le ht)

theorem circleHeight_eq_one {τ : ℝ} (hτ : 0 < τ) {p : E3} (hp : τ / 2 ≤ ‖tubeVec p‖) :
    circleHeight τ p = 1 := by
  refine saturate_of_ge ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (tubeVec p)]

theorem chordHeight_le_one (s w : ℝ) : chordHeight s w ≤ 1 := saturate_le_one _

theorem modelHeight_pos_iff {τ s : ℝ} (hs : 0 < s) {p : E3} :
    0 < modelHeight τ s p ↔ 0 < circleHeight τ p ∧ p 1 < s := by
  rw [← chordHeight_pos_iff hs (w := p 1)]
  refine ⟨fun h => ?_, fun h => mul_pos h.1 h.2⟩
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h' | h'
  · exact h'
  · exact absurd h'.1 (not_lt.2 (circleHeight_nonneg τ p))

theorem modelHeight_le {τ s : ℝ} (p : E3) : modelHeight τ s p ≤ circleHeight τ p :=
  mul_le_of_le_one_right (circleHeight_nonneg τ p) (chordHeight_le_one s _)

variable {τ s κ : ℝ}

theorem rayPoint_apply (κ : ℝ) (q : ℂ × ℝ) :
    rayPoint κ q 0 = q.2 / ‖q.1‖ * q.1.re ∧ rayPoint κ q 1 = q.2 / ‖q.1‖ * q.1.im ∧
      rayPoint κ q 2 = κ * (‖q.1‖ - 1) := by
  simp [rayPoint]

theorem tubeVec_rayPoint {q : ℂ × ℝ} (hw : q.1 ≠ 0) (hr : 0 ≤ q.2) :
    ‖tubeVec (rayPoint κ q)‖ ^ 2 = (1 - q.2) ^ 2 + (κ * (‖q.1‖ - 1)) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := rayPoint_apply κ q
  have hn := norm_pos_iff.2 hw
  have h3 : √(q.1.re ^ 2 + q.1.im ^ 2) = ‖q.1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  rw [norm_sq_tubeVec, h0, h1, h2, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg hr hn.le), h3, div_mul_cancel₀ _ hn.ne']

/-- The height along a ray. -/
theorem modelHeight_rayPoint {q : ℂ × ℝ} (hw : q.1 ≠ 0) (hr : 0 ≤ q.2) :
    modelHeight τ s (rayPoint κ q) =
      saturate (((1 - q.2) ^ 2 + (κ * (‖q.1‖ - 1)) ^ 2) / (τ / 2) ^ 2) *
        chordHeight s (q.2 * (q.1.im / ‖q.1‖)) := by
  rw [modelHeight, circleHeight, tubeVec_rayPoint hw hr, (rayPoint_apply κ q).2.1,
    mul_comm_div]

/-- **The height decreases along rays** where it is small and positive. -/
theorem modelHeight_strictAnti (hτ : 0 < τ) (hs : 0 < s) {w : ℂ} (hw : w ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h0 : 0 < modelHeight τ s (rayPoint κ (w, b)))
    (h4 : modelHeight τ s (rayPoint κ (w, b)) < 1 / 4) :
    modelHeight τ s (rayPoint κ (w, b)) < modelHeight τ s (rayPoint κ (w, a)) := by
  rw [modelHeight_rayPoint hw (ha.trans hab.le)] at h0 h4 ⊢
  rw [modelHeight_rayPoint hw ha]
  dsimp only at h0 h4 ⊢
  set c := κ * (‖w‖ - 1)
  set v := w.im / ‖w‖
  have hτ2 : 0 < (τ / 2) ^ 2 := by positivity
  have hlt : ((1 - b) ^ 2 + c ^ 2) / (τ / 2) ^ 2 < ((1 - a) ^ 2 + c ^ 2) / (τ / 2) ^ 2 :=
    div_lt_div_of_pos_right (by nlinarith) hτ2
  have hA0 : 0 ≤ saturate (((1 - b) ^ 2 + c ^ 2) / (τ / 2) ^ 2) := saturate_nonneg (by positivity)
  have hB0 : 0 < chordHeight s (b * v) := pos_of_mul_pos_right h0 hA0
  have hA : 0 < saturate (((1 - b) ^ 2 + c ^ 2) / (τ / 2) ^ 2) := pos_of_mul_pos_left h0 hB0.le
  have hAm := saturate_monotone hlt.le
  have hBm : chordHeight s (b * v) ≤ chordHeight s (a * v) := by
    rcases le_total 0 v with hv | hv
    · exact saturate_monotone (div_le_div_of_nonneg_right (by nlinarith) hs.le)
    · rw [chordHeight_eq_one hs (show a * v ≤ s / 2 by nlinarith)]
      exact chordHeight_le_one s _
  rcases lt_or_ge (saturate (((1 - b) ^ 2 + c ^ 2) / (τ / 2) ^ 2)) (1 / 2) with hs1 | hs1
  · exact mul_lt_mul (saturate_lt_saturate hs1 hlt) hBm hB0 (hA.le.trans hAm)
  · have hB : chordHeight s (b * v) < 1 / 2 := by nlinarith
    have hv : 0 < v := by
      by_contra hv
      rw [chordHeight_eq_one hs (show b * v ≤ s / 2 by nlinarith [not_lt.1 hv])] at hB
      linarith
    exact mul_lt_mul' hAm (saturate_lt_saturate hB
      (div_lt_div_of_pos_right (by nlinarith) hs)) hB0.le (hA.trans_le hAm)

/-- Where the height is positive it does not increase along rays. -/
theorem modelHeight_anti (hτ : 0 < τ) (hs : 0 < s) {w : ℂ} (hw : w ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h0 : 0 < modelHeight τ s (rayPoint κ (w, b))) :
    modelHeight τ s (rayPoint κ (w, b)) ≤ modelHeight τ s (rayPoint κ (w, a)) := by
  rw [modelHeight_rayPoint hw (ha.trans hab)] at h0 ⊢
  rw [modelHeight_rayPoint hw ha]
  dsimp only at h0 ⊢
  set c := κ * (‖w‖ - 1)
  set v := w.im / ‖w‖
  have hA0 : 0 ≤ saturate (((1 - b) ^ 2 + c ^ 2) / (τ / 2) ^ 2) := saturate_nonneg (by positivity)
  have hle : ((1 - b) ^ 2 + c ^ 2) / (τ / 2) ^ 2 ≤ ((1 - a) ^ 2 + c ^ 2) / (τ / 2) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hBm : chordHeight s (b * v) ≤ chordHeight s (a * v) := by
    rcases le_total 0 v with hv | hv
    · exact saturate_monotone (div_le_div_of_nonneg_right (by nlinarith) hs.le)
    · rw [chordHeight_eq_one hs (show a * v ≤ s / 2 by nlinarith)]
      exact chordHeight_le_one s _
  exact mul_le_mul (saturate_monotone hle) hBm (pos_of_mul_pos_right h0 hA0).le
    (hA0.trans (saturate_monotone hle))

theorem innerRadius_pos (hτ : τ < 1) (hs : 0 < s) (z : ℂ) : 0 < innerRadius τ s z :=
  lt_min (by linarith) (div_pos hs (mul_pos two_pos (lt_max_of_lt_right (by linarith))))

theorem innerRadius_le (z : ℂ) : innerRadius τ s z ≤ 1 - τ / 2 := min_le_left _ _

theorem continuous_innerRadius (hs : 0 < s) : Continuous (innerRadius τ s) :=
  continuous_const.min (continuous_const.div
    (continuous_const.mul (Complex.continuous_im.max continuous_const))
    fun _ => (mul_pos two_pos (lt_max_of_lt_right (by linarith))).ne')

/-- Inside the loop the height is full. -/
theorem modelHeight_eq_one (hτ : 0 < τ) (hs : 0 < s) {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ innerRadius τ s (‖w‖⁻¹ • w)) : modelHeight τ s (rayPoint κ (w, r)) = 1 := by
  rw [modelHeight_rayPoint hw hr]
  dsimp only
  have him : (‖w‖⁻¹ • w).im = w.im / ‖w‖ := by
    rw [Complex.smul_im, smul_eq_mul, inv_mul_eq_div]
  have h1 : r * (w.im / ‖w‖) ≤ s / 2 := by
    rcases le_total (w.im / ‖w‖) 0 with hv | hv
    · nlinarith
    · have hle := hr'.trans (min_le_right _ _)
      rw [him, le_div_iff₀ (mul_pos two_pos (lt_max_of_lt_right (by linarith)))] at hle
      nlinarith [le_max_left (w.im / ‖w‖) (s / 4)]
  have h2 : (3 : ℝ) / 4 ≤ ((1 - r) ^ 2 + (κ * (‖w‖ - 1)) ^ 2) / (τ / 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hr'.trans (innerRadius_le _), sq_nonneg (κ * (‖w‖ - 1))]
  rw [saturate_of_ge h2, chordHeight_eq_one hs h1, mul_one]

/-- Between the loop and the circle the rays stay in the domain. -/
theorem rayPoint_mem_chordDomain (hτ : 0 < τ) (hs : 0 < s) {w : ℂ} (hw : w ≠ 0)
    (hκ : |κ * (‖w‖ - 1)| < τ / 2) {r : ℝ} (hr : innerRadius τ s (‖w‖⁻¹ • w) ≤ r) (hr0 : 0 < r)
    (hr1 : r < 1 + τ / 2) (hτ1 : τ < 1) : rayPoint κ (w, r) ∈ chordDomain τ := by
  obtain ⟨h0, h1, h2⟩ := rayPoint_apply κ (w, r)
  dsimp only at h0 h1 h2
  by_cases hr2 : 1 - τ / 2 ≤ r
  · left
    show ‖tubeVec (rayPoint κ (w, r))‖ < τ
    refine lt_of_pow_lt_pow_left₀ 2 hτ.le ?_
    rw [tubeVec_rayPoint hw hr0.le]
    have h3 := abs_lt.1 hκ
    dsimp only
    nlinarith
  · right
    have him : (‖w‖⁻¹ • w).im = w.im / ‖w‖ := by
      rw [Complex.smul_im, smul_eq_mul, inv_mul_eq_div]
    have hn := norm_pos_iff.2 hw
    have h4 : s / 4 < w.im / ‖w‖ := by
      by_contra h4
      refine hr2 (le_trans ?_ hr)
      rw [innerRadius, him, max_eq_right (not_lt.1 h4)]
      refine le_min le_rfl ?_
      rw [show s / (2 * (s / 4)) = 2 by field_simp; ring]
      linarith
    have hi : w.im / ‖w‖ ≤ 1 :=
      (div_le_one hn).2 ((le_abs_self _).trans (Complex.abs_im_le_norm w))
    have hre : |w.re| / ‖w‖ ≤ 1 := (div_le_one hn).2 (Complex.abs_re_le_norm w)
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rw [h0, abs_mul, abs_div, abs_of_pos hr0, abs_of_pos hn, div_mul_eq_mul_div,
        mul_div_assoc]
      nlinarith
    · rw [h1, mul_comm_div]
      exact mul_pos hr0 (lt_trans (by linarith) h4)
    · rw [h1, mul_comm_div]
      nlinarith
    · rw [h2]; linarith

/-- Where the height is small and positive, it has negative derivative along the ray. -/
theorem exists_hasDerivAt_neg (hτ : 0 < τ) (hs : 0 < s) {w : ℂ} (hw : w ≠ 0) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (h0 : 0 < modelHeight τ s (rayPoint κ (w, r)))
    (h4 : modelHeight τ s (rayPoint κ (w, r)) < 1 / 4) :
    ∃ d < 0, HasDerivAt (fun x => modelHeight τ s (rayPoint κ (w, x))) d r := by
  set c := κ * (‖w‖ - 1)
  set v := w.im / ‖w‖
  set A : ℝ → ℝ := fun x => ((1 - x) ^ 2 + c ^ 2) / (τ / 2) ^ 2
  set B : ℝ → ℝ := fun x => 4 * (s - x * v) / s
  have hev : (fun x => modelHeight τ s (rayPoint κ (w, x))) =ᶠ[𝓝 r]
      fun x => saturate (A x) * saturate (B x) :=
    (lt_mem_nhds hr).mono fun x hx => modelHeight_rayPoint hw (le_of_lt hx)
  rw [hev.eq_of_nhds] at h0 h4
  have hA0 : 0 ≤ saturate (A r) := saturate_nonneg (by positivity)
  have hB0 : 0 < saturate (B r) := pos_of_mul_pos_right h0 hA0
  have hA : 0 < saturate (A r) := pos_of_mul_pos_left h0 hB0.le
  have hsd : ∀ t, HasDerivAt saturate (deriv saturate t) t := fun t =>
    (contDiff_saturate.differentiable (by simp) t).hasDerivAt
  have hA' : HasDerivAt A (-2 * (1 - r) / (τ / 2) ^ 2) r := by
    simpa using ((((hasDerivAt_id r).const_sub 1).pow 2).add_const (c ^ 2)).div_const ((τ / 2) ^ 2)
  have hB' : HasDerivAt B (-4 * v / s) r := by
    simpa using ((((hasDerivAt_id r).mul_const v).const_sub s).const_mul 4).div_const s
  refine ⟨_, ?_, (((hsd _).comp r hA').mul ((hsd _).comp r hB')).congr_of_eventuallyEq hev⟩
  have hd : ∀ t, 0 ≤ deriv saturate t := fun t => saturate_monotone.deriv_nonneg
  have hlow : ∀ t, saturate t < 1 / 2 → deriv saturate t = 1 := fun t ht => by
    have ht' : t < 1 / 2 := not_le.1 fun h =>
      absurd ((saturate_of_le le_rfl).symm.le.trans (saturate_monotone h)) (not_le.2 ht)
    have he : saturate =ᶠ[𝓝 t] id :=
      eventually_of_mem (Iio_mem_nhds ht') fun x hx => saturate_of_le (le_of_lt hx)
    rw [he.deriv_eq, deriv_id]
  have hhigh : ∀ t, 3 / 4 < t → deriv saturate t = 0 := fun t ht => by
    have he : saturate =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      eventually_of_mem (Ioi_mem_nhds ht) fun x hx => saturate_of_ge (le_of_lt hx)
    rw [he.deriv_eq, deriv_const]
  have ha' : -2 * (1 - r) / (τ / 2) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hb' : deriv saturate (B r) * (-4 * v / s) ≤ 0 := by
    rcases le_or_gt 0 v with hv | hv
    · exact mul_nonpos_of_nonneg_of_nonpos (hd _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
    · rw [hhigh _ (by simp only [B]; rw [lt_div_iff₀ hs]; nlinarith), zero_mul]
  show deriv saturate (A r) * (-2 * (1 - r) / (τ / 2) ^ 2) * saturate (B r) +
    saturate (A r) * (deriv saturate (B r) * (-4 * v / s)) < 0
  rcases lt_or_ge (saturate (A r)) (1 / 2) with hs1 | hs1
  · rw [hlow _ hs1]
    nlinarith [mul_neg_of_neg_of_pos ha' hB0, mul_nonpos_of_nonneg_of_nonpos hA.le hb']
  · have hB : saturate (B r) < 1 / 2 := by nlinarith
    have hv : 0 < v := by
      by_contra hv
      rw [saturate_of_ge (show 3 / 4 ≤ B r by
        simp only [B]; rw [le_div_iff₀ hs]; nlinarith [not_lt.1 hv])] at hB
      linarith
    rw [hlow _ hB, one_mul]
    have h5 : -4 * v / s < 0 := div_neg_of_neg_of_pos (by linarith) hs
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (hd (A r)) ha'.le, mul_neg_of_pos_of_neg hA h5]

theorem contDiffAt_tubeVec_sq {p : E3} (hp : 0 < √(p 0 ^ 2 + p 1 ^ 2)) :
    ContDiffAt ℝ ∞ (fun q => ‖tubeVec q‖ ^ 2) p :=
  (contDiffAt_tubeVec hp).norm_sq ℝ

theorem contDiffAt_circleHeight {p : E3} (hp : 0 < √(p 0 ^ 2 + p 1 ^ 2)) :
    ContDiffAt ℝ ∞ (circleHeight τ) p :=
  contDiff_saturate.contDiffAt.comp p ((contDiffAt_tubeVec_sq hp).div_const _)

theorem contDiff_chordHeight (s : ℝ) : ContDiff ℝ ∞ fun p : E3 => chordHeight s (p 1) :=
  contDiff_saturate.comp ((contDiff_const.mul (contDiff_const.sub
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)).div_const s)

theorem contDiffAt_modelHeight {p : E3} (hp : 0 < √(p 0 ^ 2 + p 1 ^ 2)) :
    ContDiffAt ℝ ∞ (modelHeight τ s) p :=
  (contDiffAt_circleHeight hp).mul (contDiff_chordHeight s).contDiffAt

/-- **The collar of a level curve.** -/
theorem exists_levelCollar (hτ : 0 < τ) (hτ1 : τ < 1) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε < 1 / 8) (hκ : 0 < κ) (hκτ : κ < τ / 2) (hκε : κ ^ 2 / (τ / 2) ^ 2 < ε / 2) :
    ∃ T : OpenPartialHomeomorph (ℂ × ℝ) E3,
      T.source = {q | ‖q.1‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ |q.2| < ε / 2} ∧
      ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target ∧
      T.target ⊆ chordDomain τ ∧ (∀ q ∈ T.source, modelHeight τ s (T q) = ε + q.2) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ l, |l| < ε / 2 → ∃ r, innerRadius τ s u < r ∧ r < 1 ∧
        T (u, l) = planePoint (r • u) ∧ modelHeight τ s (planePoint (r • u)) = ε + l ∧
        ∀ x, 0 ≤ x → x < 1 → modelHeight τ s (planePoint (x • u)) = ε + l → x = r := by
  set V : Set ℂ := {w | ‖w‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)}
  set H : ℂ × ℝ → ℝ := fun q => modelHeight τ s (rayPoint κ q) - ε
  set dom : Set (ℂ × ℝ) := {q | q.1 ∈ V ∧ 0 < q.2 ∧ q.2 < 1}
  have hdom : IsOpen dom :=
    ((isOpen_Ioo.preimage continuous_norm).preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hne : ∀ {w}, w ∈ V → w ≠ 0 := fun {w} hw h0 => by
    rw [h0] at hw
    have := hw.1
    rw [norm_zero] at this
    linarith
  have hoff : ∀ {w}, w ∈ V → |κ * (‖w‖ - 1)| < κ := fun {w} hw => by
    rw [abs_mul, abs_of_pos hκ]
    exact mul_lt_of_lt_one_right hκ (abs_lt.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  -- the ray coordinates
  have hRP : ContDiffOn ℝ ∞ (rayPoint κ) {q | q.1 ≠ 0} := fun q hq => by
    have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q := contDiffAt_fst.norm ℝ hq
    have hco : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => q.2 / ‖q.1‖) q :=
      contDiffAt_snd.div hn (norm_ne_zero_iff.2 hq)
    refine (contDiffAt_euclidean.2 fun i => ?_).contDiffWithinAt
    fin_cases i <;> simp [rayPoint]
    · exact hco.mul (Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_fst)
    · exact hco.mul (Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_fst)
    · exact contDiffAt_const.mul (hn.sub contDiffAt_const)
  have haxis : ∀ q ∈ dom, √(rayPoint κ q 0 ^ 2 + rayPoint κ q 1 ^ 2) = q.2 := fun q hq => by
    obtain ⟨h0, h1, -⟩ := rayPoint_apply κ q
    have hn := norm_pos_iff.2 (hne hq.1)
    have h3 : √(q.1.re ^ 2 + q.1.im ^ 2) = ‖q.1‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    rw [h0, h1, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_nonneg hq.2.1.le hn.le), h3, div_mul_cancel₀ _ hn.ne']
  have hH : ContDiffOn ℝ ∞ H dom := fun q hq =>
    (((contDiffAt_modelHeight (by rw [haxis q hq]; exact hq.2.1)).comp q
      (hRP.contDiffAt ((isOpen_ne.preimage continuous_fst).mem_nhds (hne hq.1)))).sub
        contDiffAt_const).contDiffWithinAt
  set src : Set (ℂ × ℝ) := dom ∩ H ⁻¹' Ioo (-(ε / 2)) (ε / 2)
  have hsrc : IsOpen src := hH.continuousOn.isOpen_inter_preimage hdom isOpen_Ioo
  set Sh : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, H q)
  have hsmall : ∀ q ∈ src, 0 < modelHeight τ s (rayPoint κ q) ∧
      modelHeight τ s (rayPoint κ q) < 1 / 4 := fun q hq => by
    have h1 : -(ε / 2) < H q ∧ H q < ε / 2 := hq.2
    simp only [H] at h1
    constructor <;> linarith
  have hinj : InjOn Sh src := by
    intro q hq q' hq' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change q.1 = q'.1 at h1
    have h2' : modelHeight τ s (rayPoint κ q) = modelHeight τ s (rayPoint κ q') :=
      sub_left_injective h2
    refine Prod.ext h1 ?_
    rcases lt_trichotomy q.2 q'.2 with hlt | heq | hlt
    · have h3 := modelHeight_strictAnti hτ hs (hne hq'.1.1) hq.1.2.1.le hlt hq'.1.2.2.le
        (hsmall q' hq').1 (hsmall q' hq').2
      rw [show (q'.1, q'.2) = q' from rfl, show (q'.1, q.2) = q from Prod.ext h1.symm rfl] at h3
      exact absurd h2' h3.ne'
    · exact heq
    · have h3 := modelHeight_strictAnti hτ hs (hne hq.1.1) hq'.1.2.1.le hlt hq.1.2.2.le
        (hsmall q hq).1 (hsmall q hq).2
      rw [show (q.1, q.2) = q from rfl, show (q.1, q'.2) = q' from Prod.ext h1 rfl] at h3
      exact absurd h2' h3.ne
  have hdet : ∀ q ∈ src, (fderiv ℝ Sh q).det ≠ 0 := fun q hq => by
    obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_neg hτ hs (hne hq.1.1) hq.1.2.1 hq.1.2.2
      (hsmall q hq).1 (hsmall q hq).2
    have hdH := ((hH.contDiffAt (hdom.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt (fun x : ℝ => (q.1, x)) ((0 : ℂ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have h1 : fderiv ℝ H q (0, 1) = d :=
      (hdH.comp_hasDerivAt_of_eq q.2 hl rfl).unique (hder.sub_const ε)
    have hSh : HasFDerivAt Sh ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ H q)) q :=
      hasFDerivAt_fst.prodMk hdH
    rw [hSh.fderiv]
    refine ((LinearMap.isUnit_det _) ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot'.2 fun v hv => ?_))).ne_zero
    have hv1 : v.1 = 0 := (Prod.ext_iff.1 hv).1
    have hv2 : fderiv ℝ H q v = 0 := (Prod.ext_iff.1 hv).2
    have hdec : v = v.2 • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp [hv1]
    rw [hdec, map_smul, h1, smul_eq_mul, mul_eq_zero] at hv2
    rw [hdec, hv2.resolve_right hd.ne, zero_smul]
  obtain ⟨P, hPs, hP, hPsm⟩ := Schoenflies.exists_openPartialHomeomorph_of_contDiffOn hsrc
    ((contDiff_fst.contDiffOn).prodMk (hH.mono inter_subset_left)) hinj hdet
  -- every value is taken
  have hsurj : ∀ w ∈ V, ∀ l, |l| < ε / 2 → ∃ r, innerRadius τ s (‖w‖⁻¹ • w) < r ∧ r < 1 ∧
      (w, r) ∈ src ∧ H (w, r) = l := fun w hw l hl => by
    set a := innerRadius τ s (‖w‖⁻¹ • w)
    have ha : 0 < a := innerRadius_pos hτ1 hs _
    have ha1 : a < 1 := (innerRadius_le _).trans_lt (by linarith)
    have hcont : ContinuousOn (fun r => modelHeight τ s (rayPoint κ (w, r))) (Icc a 1) := by
      refine ContinuousOn.congr ?_ fun r hr => modelHeight_rayPoint (hne hw) (ha.le.trans hr.1)
      dsimp only
      exact ((contDiff_saturate.continuous.comp (by fun_prop)).mul
        (contDiff_saturate.continuous.comp ((continuous_const.mul (continuous_const.sub
          (continuous_id.mul continuous_const))).div_const s))).continuousOn
    have hat1 : modelHeight τ s (rayPoint κ (w, 1)) < ε + l := by
      refine (modelHeight_le _).trans_lt
        ((circleHeight_le (t := κ ^ 2 / (τ / 2) ^ 2) ?_ (by linarith)).trans_lt
          (hκε.trans (by linarith [(abs_lt.1 hl).1])))
      rw [tubeVec_rayPoint (hne hw) zero_le_one, sub_self, zero_pow two_ne_zero, zero_add]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact sq_le_sq' (by linarith [(abs_lt.1 (hoff hw)).1]) (abs_lt.1 (hoff hw)).2.le
    have hata : modelHeight τ s (rayPoint κ (w, a)) = 1 :=
      modelHeight_eq_one hτ hs (hne hw) ha.le le_rfl
    obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc' ha1.le hcont
      (show ε + l ∈ Icc _ _ from ⟨hat1.le, by rw [hata]; linarith [(abs_lt.1 hl).2]⟩)
    have hra : a < r := lt_of_le_of_ne hr.1 fun h => by
      dsimp only at hreq
      rw [← h, hata] at hreq; linarith [(abs_lt.1 hl).2]
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => by rw [h] at hreq; linarith
    have hHr : H (w, r) = l := by simp only [H]; linarith
    refine ⟨r, hra, hr1, ⟨⟨hw, ha.trans hra, hr1⟩, ?_⟩, hHr⟩
    show H (w, r) ∈ Ioo (-(ε / 2)) (ε / 2)
    rw [hHr]; exact abs_lt.1 hl
  have himg : P.target = {q | q.1 ∈ V ∧ |q.2| < ε / 2} := by
    rw [← P.image_source_eq_target, hP, hPs]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hq.1.1, abs_lt.2 hq.2⟩
    · obtain ⟨r, -, -, hmem, hr⟩ := hsurj q.1 hq.1 q.2 hq.2
      exact ⟨_, hmem, Prod.ext rfl hr⟩
  set back : E3 → ℂ × ℝ := fun p =>
    (((1 + p 2 / κ) / √(p 0 ^ 2 + p 1 ^ 2)) • (⟨p 0, p 1⟩ : ℂ), √(p 0 ^ 2 + p 1 ^ 2))
  set O : Set (ℂ × ℝ) := {q | q.1 ∈ V ∧ 0 < q.2}
  set O' : Set E3 := {p | 0 < √(p 0 ^ 2 + p 1 ^ 2) ∧ |p 2| < κ / 2}
  have hOne : ∀ q ∈ O, q.1 ≠ 0 := fun q hq => hne hq.1
  have hback1 : ∀ q ∈ O, rayPoint κ q ∈ O' ∧ back (rayPoint κ q) = q := fun q hq => by
    obtain ⟨h0, h1, h2⟩ := rayPoint_apply κ q
    have hn := norm_pos_iff.2 (hne hq.1)
    have hax : √(rayPoint κ q 0 ^ 2 + rayPoint κ q 1 ^ 2) = q.2 := by
      have h3 : √(q.1.re ^ 2 + q.1.im ^ 2) = ‖q.1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
      rw [h0, h1, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg hq.2.le hn.le), h3, div_mul_cancel₀ _ hn.ne']
    refine ⟨⟨by rw [hax]; exact hq.2, ?_⟩, Prod.ext ?_ hax⟩
    · rw [h2, abs_mul, abs_of_pos hκ]
      exact (mul_lt_mul_of_pos_left (abs_lt.2
        (show -(1 / 2 : ℝ) < ‖q.1‖ - 1 ∧ ‖q.1‖ - 1 < 1 / 2 from
          ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)) hκ).trans_le (by linarith)
    · show ((1 + rayPoint κ q 2 / κ) / _) • (⟨rayPoint κ q 0, rayPoint κ q 1⟩ : ℂ) = q.1
      rw [hax, h2, mul_div_cancel_left₀ _ hκ.ne', add_sub_cancel,
        show (⟨rayPoint κ q 0, rayPoint κ q 1⟩ : ℂ) = (q.2 / ‖q.1‖) • q.1 from
          Complex.ext (h0.trans (Complex.smul_re (q.2 / ‖q.1‖) q.1).symm)
            (h1.trans (Complex.smul_im (q.2 / ‖q.1‖) q.1).symm),
        smul_smul, div_mul_div_cancel₀ hq.2.ne', div_self hn.ne', one_smul]
  have hback2 : ∀ p ∈ O', back p ∈ O ∧ rayPoint κ (back p) = p := fun p hp => by
    obtain ⟨ha, hp2⟩ := hp
    set a := √(p 0 ^ 2 + p 1 ^ 2)
    have hc : |p 2 / κ| < 1 / 2 := by
      rw [abs_div, abs_of_pos hκ, div_lt_iff₀ hκ]; linarith
    have hc' := abs_lt.1 hc
    have hn : ‖(back p).1‖ = 1 + p 2 / κ := by
      show ‖((1 + p 2 / κ) / a) • (⟨p 0, p 1⟩ : ℂ)‖ = _
      have h3 : ‖(⟨p 0, p 1⟩ : ℂ)‖ = a := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [a, sq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) ha), h3,
        div_mul_cancel₀ _ ha.ne']
    refine ⟨⟨?_, ha⟩, ?_⟩
    · show ‖(back p).1‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      rw [hn]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨h0, h1, h2⟩ := rayPoint_apply κ (back p)
    have hcoef : a / (1 + p 2 / κ) * ((1 + p 2 / κ) / a) = 1 := by
      rw [div_mul_div_cancel₀ (by linarith), div_self ha.ne']
    refine PiLp.ext fun i => ?_
    fin_cases i
    · show rayPoint κ (back p) 0 = p 0
      rw [h0, hn]
      simp only [back, Complex.smul_re, smul_eq_mul]
      rw [← mul_assoc, hcoef, one_mul]
    · show rayPoint κ (back p) 1 = p 1
      rw [h1, hn]
      simp only [back, Complex.smul_im, smul_eq_mul]
      rw [← mul_assoc, hcoef, one_mul]
    · show rayPoint κ (back p) 2 = p 2
      rw [h2, hn]
      field_simp
      ring
  have hi : ∀ i, ContDiff ℝ ∞ fun p : E3 => p i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  have hbackC : ContDiffOn ℝ ∞ back O' := fun p hp => by
    have ha : ContDiffAt ℝ ∞ (fun q : E3 => √(q 0 ^ 2 + q 1 ^ 2)) p :=
      (((hi 0).contDiffAt.pow 2).add ((hi 1).contDiffAt.pow 2)).sqrt (Real.sqrt_pos.1 hp.1).ne'
    refine (ContDiffAt.prodMk ?_ ha).contDiffWithinAt
    exact ((contDiffAt_const.add ((hi 2).contDiffAt.div_const κ)).div ha hp.1.ne').smul
      (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
        ((hi 0).contDiffAt.prodMk (hi 1).contDiffAt))
  let Rp : OpenPartialHomeomorph (ℂ × ℝ) E3 :=
    { toFun := rayPoint κ, invFun := back, source := O, target := O'
      map_source' := fun q hq => (hback1 q hq).1, map_target' := fun p hp => (hback2 p hp).1
      left_inv' := fun q hq => (hback1 q hq).2, right_inv' := fun p hp => (hback2 p hp).2
      open_source := ((isOpen_Ioo.preimage continuous_norm).preimage continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd)
      open_target := (isOpen_lt continuous_const
          (Real.continuous_sqrt.comp
            (((hi 0).continuous.pow 2).add ((hi 1).continuous.pow 2)))).inter
        (isOpen_lt (hi 2).continuous.abs continuous_const)
      continuousOn_toFun := (hRP.continuousOn.mono hOne)
      continuousOn_invFun := hbackC.continuousOn }
  have hPback : ∀ q ∈ P.target, P.symm q ∈ src ∧ (P.symm q).1 = q.1 ∧ H (P.symm q) = q.2 :=
    fun q hq => by
    have h := P.right_inv hq
    simp only [hP] at h
    exact ⟨hPs ▸ P.map_target hq, (congrArg Prod.fst h :), (congrArg Prod.snd h :)⟩
  have hTs : (P.symm.trans Rp).source = {q | q.1 ∈ V ∧ |q.2| < ε / 2} := by
    rw [OpenPartialHomeomorph.trans_source, P.symm_source, inter_eq_left.2
      (show P.target ⊆ P.symm ⁻¹' Rp.source from
        fun q hq => ⟨(hPback q hq).1.1.1, (hPback q hq).1.1.2.1⟩), himg]
  have hmem : ∀ q, q.1 ∈ V → |q.2| < ε / 2 → q ∈ P.target := fun q h1 h2 => by
    rw [himg]; exact ⟨h1, h2⟩
  refine ⟨P.symm.trans Rp, hTs, ?_, ?_, ?_, fun q hq => ?_, fun u hu l hl => ?_⟩
  · intro q hq
    have hq' : q ∈ P.target := hq.1
    exact ((hRP.contDiffAt ((isOpen_ne.preimage continuous_fst).mem_nhds
      (hne (hPback q hq').1.1.1))).comp q
      (hPsm.2 _ hq')).contDiffWithinAt
  · intro p hp
    refine ((?_ : ContDiffAt ℝ ∞ P (back p)).comp p
      (hbackC.contDiffAt (Rp.open_target.mem_nhds hp.1))).contDiffWithinAt
    exact hPsm.1 _ hp.2
  · intro p hp
    have hp2 : back p ∈ src := hPs ▸ hp.2
    rw [← (hback2 p hp.1).2]
    obtain ⟨⟨hv, hr0, hr1⟩, hval⟩ := hp2
    refine rayPoint_mem_chordDomain hτ hs (hne hv) ((hoff hv).trans hκτ) (le_of_lt ?_) hr0
      (by linarith) hτ1
    by_contra hle
    have h1 := modelHeight_eq_one (κ := κ) hτ hs (hne hv) hr0.le (not_lt.1 hle)
    have h2 : H (back p) < ε / 2 := hval.2
    simp only [H] at h2
    rw [show ((back p).1, (back p).2) = back p from rfl] at h1
    linarith
  · have h := (hPback q (show q ∈ P.target from hq.1)).2.2
    show modelHeight τ s (rayPoint κ (P.symm q)) = ε + q.2
    simp only [H] at h
    linarith
  have hV : u ∈ V := by show ‖u‖ ∈ Ioo _ _; rw [hu]; norm_num
  obtain ⟨r, hr, hr1, hsrc', hH'⟩ := hsurj u hV l hl
  have hu0 := hne hV
  have hplane : ∀ x : ℝ, rayPoint κ (u, x) = planePoint (x • u) := fun x =>
    PiLp.ext fun i => by fin_cases i <;> simp [rayPoint, planePoint, hu]
  have hP' : P.symm (u, l) = (u, r) := by
    rw [← P.left_inv (hPs ▸ hsrc' : (u, r) ∈ P.source), hP]
    exact congrArg P.symm (Prod.ext rfl hH'.symm)
  have hval : modelHeight τ s (rayPoint κ (u, r)) = ε + l := by
    simp only [H] at hH'; linarith
  refine ⟨r, by simpa [hu] using hr, hr1, ?_, hplane r ▸ hval, fun x hx0 hx1 hx => ?_⟩
  · show rayPoint κ (P.symm (u, l)) = _
    rw [hP', hplane]
  · rw [← hplane] at hx
    have hl' := abs_lt.1 hl
    rcases lt_trichotomy x r with h | h | h
    · have := modelHeight_strictAnti (κ := κ) hτ hs hu0 hx0 h hr1.le
        (by rw [hval]; linarith) (by rw [hval]; linarith)
      linarith
    · exact h
    · have := modelHeight_strictAnti (κ := κ) hτ hs hu0 hsrc'.1.2.1.le h hx1.le
        (by rw [hx]; linarith) (by rw [hx]; linarith)
      linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.ChordDisc

end
