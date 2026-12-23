/-
The chord pairings of degree two on the S-shaped strand.
-/
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Kontsevich.HumpStrand
import Canon.Lemmas.Kontsevich.TriangleIntegral
import Canon.Lemmas.Tangle.StrandExamples
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The S-shaped strand in degree two

Between the local minimum and the local maximum of its height the S-shaped strand
`TangleB.humpKnot` meets each level in three points, with parameters `g₀ < g₁ < g₂`, and outside
this band in at most one point. The complex coordinate at a fixed height is an affine function of
the parameter, so that the forms of the three chords of a level are the logarithmic derivatives of
the differences of the parameters. The pairings of two chords that cross add up to
`-d log u ∧ d log (1 - u)`, where `u = (g₁ - g₀) / (g₂ - g₀)` rises from `0` to `1` along the
band, so that the coefficient of two crossing chords is `1/24`, the value of the closed hump.

## Main results

* `Kontsevich.HumpStrand.coefficient_crossWord`: the coefficient `1/24`.
* `Kontsevich.HumpStrand.coefficient_eq_zero`: only the words of the nine pairings of two chords
  have a coefficient in degree two.
-/

open Set Real MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace Kontsevich

namespace HumpStrand

/-- The height along the S-shaped strand in a box of height `h`. -/
def height (h t : ℝ) : ℝ := (TangleB.humpStrand (1 / 2) (1 / 4) h t).2.2

/-- The parameter of the minimum of the height, inside the strand. -/
def lowParam : ℝ := arccos (-(1 / π)) / (2 * π)

/-- The parameter of the maximum of the height, inside the strand. -/
def highParam : ℝ := 1 - lowParam

/-- The bottom of the band of levels with three points. -/
def low (h : ℝ) : ℝ := height h lowParam

/-- The top of the band of levels with three points. -/
def high (h : ℝ) : ℝ := height h highParam

/-- The first parameter of the three monotone pieces of the strand. -/
def pieceStart : Fin 3 → ℝ := ![0, lowParam, highParam]

/-- The last parameter of the three monotone pieces of the strand. -/
def pieceEnd : Fin 3 → ℝ := ![lowParam, highParam, 1]

/-- The parameter of the point of height `τ` on the piece `k` of the strand. -/
def param (h : ℝ) (k : Fin 3) (τ : ℝ) : ℝ :=
  Function.invFunOn (height h) (Icc (pieceStart k) (pieceEnd k)) τ

/-- The derivative of the parameter of a point with respect to its height. -/
def speed (h : ℝ) (k : Fin 3) (τ : ℝ) : ℝ := (deriv (height h) (param h k τ))⁻¹

variable {h : ℝ}

/-! ### The height -/

/-- The height is `h (1 - t) - (h / 2) sin (2 π t)`. -/
theorem height_eq (h t : ℝ) : height h t = h * (1 - t) - h / 2 * sin (2 * π * t) := rfl

/-- The derivative of the height. -/
theorem hasDerivAt_height (h t : ℝ) :
    HasDerivAt (height h) (-h * (1 + π * cos (2 * π * t))) t :=
  TangleB.hasDerivAt_humpStrand_height _ _ h t

/-- The height is continuous. -/
theorem continuous_height (h : ℝ) : Continuous (height h) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_height h t).continuousAt

theorem neg_inv_pi_mem : -1 < -(1 / π) ∧ -(1 / π) < 1 := by
  have hpi := Real.two_le_pi
  refine ⟨?_, ?_⟩
  · rw [neg_lt_neg_iff, div_lt_one (by positivity)]
    linarith
  · have : 0 < 1 / π := by positivity
    linarith

/-- The minimum lies in the first half of the strand. -/
theorem lowParam_mem : 0 < lowParam ∧ lowParam < 1 / 2 := by
  have hpi := Real.pi_pos
  refine ⟨div_pos (arccos_pos.2 neg_inv_pi_mem.2) (by positivity), ?_⟩
  rw [lowParam, div_lt_iff₀ (by positivity)]
  have := arccos_lt_pi.2 neg_inv_pi_mem.1
  linarith

/-- The minimum comes before the maximum. -/
theorem lowParam_lt_highParam : lowParam < highParam := by
  have := lowParam_mem.2
  unfold highParam
  linarith

/-- The maximum lies inside the strand. -/
theorem highParam_mem : 1 / 2 < highParam ∧ highParam < 1 := by
  obtain ⟨h1, h2⟩ := lowParam_mem
  constructor <;> unfold highParam <;> linarith

/-- Outside the two critical parameters the height decreases. -/
theorem deriv_height_neg (hh : 0 < h) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (ht : t < lowParam ∨ highParam < t) : deriv (height h) t < 0 := by
  have hpi := Real.pi_pos
  rw [(hasDerivAt_height h t).deriv]
  have key : -(1 / π) < cos (2 * π * t) := by
    have hc := cos_arccos neg_inv_pi_mem.1.le neg_inv_pi_mem.2.le
    have hlow : 2 * π * lowParam = arccos (-(1 / π)) := by
      unfold lowParam
      field_simp
    rw [← hc, ← hlow]
    have h2 := lowParam_mem
    rcases ht with ht | ht
    · exact strictAntiOn_cos ⟨by positivity, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    · unfold highParam at ht
      rw [← cos_two_pi_sub (2 * π * t)]
      exact strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  have h3 := mul_lt_mul_of_pos_left key hpi
  rw [mul_neg, mul_one_div_cancel hpi.ne'] at h3
  nlinarith

/-- Between the two critical parameters the height increases. -/
theorem deriv_height_pos (hh : 0 < h) {t : ℝ} (ht : t ∈ Ioo lowParam highParam) :
    0 < deriv (height h) t := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := ht
  rw [(hasDerivAt_height h t).deriv]
  have key : cos (2 * π * t) < -(1 / π) := by
    have hc := cos_arccos neg_inv_pi_mem.1.le neg_inv_pi_mem.2.le
    have hlow : 2 * π * lowParam = arccos (-(1 / π)) := by
      unfold lowParam
      field_simp
    rw [← hc, ← hlow]
    have h3 := lowParam_mem
    unfold highParam at h2
    rcases le_or_gt t (1 / 2) with h4 | h4
    · exact strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    · rw [← cos_two_pi_sub (2 * π * t)]
      exact strictAntiOn_cos ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  have h3 := mul_lt_mul_of_pos_left key hpi
  rw [mul_neg, mul_one_div_cancel hpi.ne'] at h3
  nlinarith

/-- The height decreases up to the minimum. -/
theorem strictAntiOn_first (hh : 0 < h) : StrictAntiOn (height h) (Icc 0 lowParam) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_height h).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  exact deriv_height_neg hh ht.1.le (by linarith [ht.2, lowParam_mem.2]) (Or.inl ht.2)

/-- The height increases from the minimum to the maximum. -/
theorem strictMonoOn_middle (hh : 0 < h) :
    StrictMonoOn (height h) (Icc lowParam highParam) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_height h).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  exact deriv_height_pos hh ht

/-- The height decreases after the maximum. -/
theorem strictAntiOn_last (hh : 0 < h) : StrictAntiOn (height h) (Icc highParam 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_height h).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  exact deriv_height_neg hh (by linarith [ht.1, highParam_mem.1]) ht.2.le (Or.inr ht.1)

/-- The band lies between the bottom and the top of the box. -/
theorem band_mem (hh : 0 < h) : 0 < low h ∧ low h < high h ∧ high h < h := by
  have h1 := lowParam_mem
  have hs := sin_le_one (2 * π * lowParam)
  have hlow : 0 < low h := by
    rw [low, height_eq]
    nlinarith
  refine ⟨hlow, strictMonoOn_middle hh ⟨le_rfl, lowParam_lt_highParam.le⟩
    ⟨lowParam_lt_highParam.le, le_rfl⟩ lowParam_lt_highParam, ?_⟩
  have e : high h = h - low h := by
    rw [high, low, height_eq, height_eq, highParam]
    have : sin (2 * π * (1 - lowParam)) = -sin (2 * π * lowParam) := by
      rw [mul_sub, mul_one, sin_two_pi_sub]
    rw [this]
    ring
  linarith

/-- The three pieces are intervals inside the strand. -/
theorem piece_mem (k : Fin 3) :
    0 ≤ pieceStart k ∧ pieceStart k < pieceEnd k ∧ pieceEnd k ≤ 1 := by
  have h1 := lowParam_mem
  have h2 := highParam_mem
  fin_cases k <;> simp [pieceStart, pieceEnd] <;> (repeat' constructor) <;> linarith [lowParam_lt_highParam]

/-- The height is injective on each piece. -/
theorem injOn_piece (hh : 0 < h) (k : Fin 3) :
    InjOn (height h) (Icc (pieceStart k) (pieceEnd k)) := by
  fin_cases k
  · exact (strictAntiOn_first hh).injOn
  · exact (strictMonoOn_middle hh).injOn
  · exact (strictAntiOn_last hh).injOn

/-- Every piece runs through the whole band. -/
theorem band_subset_image (hh : 0 < h) (k : Fin 3) :
    Icc (low h) (high h) ⊆ height h '' Icc (pieceStart k) (pieceEnd k) := by
  obtain ⟨hb0, hb1, hb2⟩ := band_mem hh
  have hzero : height h 0 = h := by simp [height_eq]
  have hone : height h 1 = 0 := by simp [height_eq]
  have hc : ∀ s : Set ℝ, ContinuousOn (height h) s := fun _ => (continuous_height h).continuousOn
  have h1 := lowParam_mem
  have h2 := highParam_mem
  fin_cases k
  · refine Subset.trans (Icc_subset_Icc_right ?_) (intermediate_value_Icc' h1.1.le (hc _))
    rw [hzero]
    exact hb2.le
  · exact intermediate_value_Icc lowParam_lt_highParam.le (hc _)
  · refine Subset.trans (Icc_subset_Icc_left ?_) (intermediate_value_Icc' h2.2.le (hc _))
    rw [hone]
    exact hb0.le

/-- The point of a piece at a height of the band. -/
theorem param_mem (hh : 0 < h) (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Icc (low h) (high h)) :
    param h k τ ∈ Icc (pieceStart k) (pieceEnd k) ∧ height h (param h k τ) = τ :=
  ⟨Function.invFunOn_mem (band_subset_image hh k hτ),
    Function.invFunOn_eq (band_subset_image hh k hτ)⟩

/-- A point of a piece is the point of the piece at its height. -/
theorem param_height (hh : 0 < h) (k : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (pieceStart k) (pieceEnd k)) : param h k (height h t) = t :=
  (injOn_piece hh k).leftInvOn_invFunOn ht

/-- At the bottom of the band the first two points meet at the minimum. -/
theorem param_low (hh : 0 < h) :
    param h 0 (low h) = lowParam ∧ param h 1 (low h) = lowParam :=
  ⟨param_height hh 0 ⟨lowParam_mem.1.le, le_rfl⟩,
    param_height hh 1 ⟨le_rfl, lowParam_lt_highParam.le⟩⟩

/-- At the top of the band the last two points meet at the maximum. -/
theorem param_high (hh : 0 < h) :
    param h 1 (high h) = highParam ∧ param h 2 (high h) = highParam :=
  ⟨param_height hh 1 ⟨lowParam_lt_highParam.le, le_rfl⟩,
    param_height hh 2 ⟨le_rfl, highParam_mem.2.le⟩⟩

/-- In the band the parameter of a point of a piece is continuous in the height. -/
theorem continuousOn_param (hh : 0 < h) (k : Fin 3) :
    ContinuousOn (param h k) (Icc (low h) (high h)) := by
  refine ContinuousOn.mono ?_ (band_subset_image hh k)
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨height h '' (Icc (pieceStart k) (pieceEnd k) ∩ C),
      ((isCompact_Icc.inter_right hC).image (continuous_height h)).isClosed, ?_⟩
  ext τ
  constructor
  · rintro ⟨hC', t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht, ?_⟩, rfl⟩, t, ht, rfl⟩
    rwa [mem_preimage, param_height hh k ht] at hC'
  · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, himage⟩
    exact ⟨by rwa [mem_preimage, param_height hh k ht], himage⟩

/-- Inside the band the point of a piece is inside the piece. -/
theorem param_mem_Ioo (hh : 0 < h) (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Ioo (low h) (high h)) :
    param h k τ ∈ Ioo (pieceStart k) (pieceEnd k) := by
  obtain ⟨⟨ha, hb⟩, he⟩ := param_mem hh k (Ioo_subset_Icc_self hτ)
  obtain ⟨hb0, hb1, hb2⟩ := band_mem hh
  have hzero : height h 0 = h := by simp [height_eq]
  have hone : height h 1 = 0 := by simp [height_eq]
  refine ⟨lt_of_le_of_ne ha fun e => ?_, lt_of_le_of_ne hb fun e => ?_⟩
  · rw [← e] at he
    fin_cases k
    · exact absurd (hzero.symm.trans he) (by linarith [hτ.2])
    · exact absurd he hτ.1.ne
    · exact absurd he hτ.2.ne'
  · rw [e] at he
    fin_cases k
    · exact absurd he hτ.1.ne
    · exact absurd he hτ.2.ne'
    · exact absurd (hone.symm.trans he) (by linarith [hτ.1])

/-- At the points of a level inside the band the height is not critical. -/
theorem deriv_height_param (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Ioo (low h) (high h)) :
    deriv (height h) (param h 0 τ) < 0 ∧ 0 < deriv (height h) (param h 1 τ) ∧
      deriv (height h) (param h 2 τ) < 0 := by
  have h0 := param_mem_Ioo hh 0 hτ
  have h2 := param_mem_Ioo hh 2 hτ
  exact ⟨deriv_height_neg hh h0.1.le (h0.2.le.trans (piece_mem 0).2.2) (Or.inl h0.2),
    deriv_height_pos hh (param_mem_Ioo hh 1 hτ),
    deriv_height_neg hh ((piece_mem 2).1.trans h2.1.le) h2.2.le (Or.inr h2.1)⟩

/-- The speeds of the three points: the first and the last move backwards as the height rises,
the middle one forwards. -/
theorem speed_sign (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Ioo (low h) (high h)) :
    speed h 0 τ < 0 ∧ 0 < speed h 1 τ ∧ speed h 2 τ < 0 := by
  obtain ⟨h0, h1, h2⟩ := deriv_height_param hh hτ
  exact ⟨inv_lt_zero.2 h0, inv_pos.2 h1, inv_lt_zero.2 h2⟩

/-- Inside the band the parameter of a point of a piece has the derivative `1 / f'`. -/
theorem hasDerivAt_param (hh : 0 < h) (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Ioo (low h) (high h)) :
    HasDerivAt (param h k) (speed h k τ) τ := by
  have hI := param_mem_Ioo hh k hτ
  have he := (param_mem hh k (Ioo_subset_Icc_self hτ)).2
  have hne : deriv (height h) (param h k τ) ≠ 0 := by
    obtain ⟨h0, h1, h2⟩ := deriv_height_param hh hτ
    fin_cases k
    · exact h0.ne
    · exact h1.ne'
    · exact h2.ne
  have hstrict : HasStrictDerivAt (height h) (deriv (height h) (param h k τ)) (param h k τ) := by
    have hsmooth : ContDiff ℝ 1 (height h) :=
      ((TangleB.humpStrand_contDiff (1 / 2) (1 / 4) h).snd.snd).of_le (by norm_cast)
    exact hsmooth.contDiffAt.hasStrictDerivAt one_ne_zero
  have hcont : ContinuousAt (param h k) τ :=
    ((continuousOn_param hh k).continuousAt (Icc_mem_nhds hτ.1 hτ.2))
  refine (hstrict.hasDerivAt.of_local_left_inverse hcont hne ?_)
  filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with y hy
  exact (param_mem hh k hy).2

/-- The points of one level follow the pieces. -/
theorem param_lt_param (hh : 0 < h) {τ σ : ℝ} (hτ : τ ∈ Ioo (low h) (high h))
    (hσ : σ ∈ Ioo (low h) (high h)) {i j : Fin 3} (hij : i < j) :
    param h i τ < param h j σ := by
  have hi := (param_mem_Ioo hh i hτ).2
  have hj := (param_mem_Ioo hh j hσ).1
  have h12 := lowParam_lt_highParam
  fin_cases i <;> fin_cases j <;> simp [pieceStart, pieceEnd] at hij hi hj ⊢ <;> linarith

/-- A point of the strand at a height inside the band is on one of the three pieces. -/
theorem exists_eq_param (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin 3, t = param h k (height h t) := by
  rcases le_or_gt t lowParam with h1 | h1
  · exact ⟨0, (param_height hh 0 ⟨ht.1, h1⟩).symm⟩
  rcases le_or_gt t highParam with h2 | h2
  · exact ⟨1, (param_height hh 1 ⟨h1.le, h2⟩).symm⟩
  · exact ⟨2, (param_height hh 2 ⟨h2.le, ht.2⟩).symm⟩

/-- Outside the band a level meets the strand at most once. -/
theorem eq_of_height_eq (hh : 0 < h) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : height h s = height h t) (hout : height h s < low h ∨ high h < height h s) : s = t := by
  have hcase : ∀ u ∈ Icc (0 : ℝ) 1, (height h u < low h → highParam ≤ u) ∧
      (high h < height h u → u ≤ lowParam) := by
    intro u hu
    obtain ⟨-, hb1, -⟩ := band_mem hh
    have hl := lowParam_lt_highParam
    rcases le_or_gt u lowParam with h1 | h1
    · refine ⟨fun hlt => ?_, fun _ => h1⟩
      have : low h ≤ height h u :=
        (strictAntiOn_first hh).antitoneOn ⟨hu.1, h1⟩ ⟨lowParam_mem.1.le, le_rfl⟩ h1
      exact absurd hlt this.not_gt
    rcases le_or_gt u highParam with h2 | h2
    · have hlo : low h ≤ height h u :=
        (strictMonoOn_middle hh).monotoneOn ⟨le_rfl, hl.le⟩ ⟨h1.le, h2⟩ h1.le
      have hhi : height h u ≤ high h :=
        (strictMonoOn_middle hh).monotoneOn ⟨h1.le, h2⟩ ⟨hl.le, le_rfl⟩ h2
      exact ⟨fun hlt => absurd hlt hlo.not_gt, fun hlt => absurd hlt hhi.not_gt⟩
    · refine ⟨fun _ => h2.le, fun hlt => ?_⟩
      have : height h u ≤ high h :=
        (strictAntiOn_last hh).antitoneOn ⟨le_rfl, highParam_mem.2.le⟩ ⟨h2.le, hu.2⟩ h2.le
      exact absurd hlt this.not_gt
  rcases hout with hout | hout
  · exact (strictAntiOn_last hh).injOn ⟨(hcase s hs).1 hout, hs.2⟩
      ⟨(hcase t ht).1 (he ▸ hout), ht.2⟩ he
  · exact (strictAntiOn_first hh).injOn ⟨hs.1, (hcase s hs).2 hout⟩
      ⟨ht.1, (hcase t ht).2 (he ▸ hout)⟩ he

/-! ### The ratio along the band -/

/-- The ratio `(g₁ - g₀) / (g₂ - g₀)` of the parameters of the three points. -/
def ratioRaw (h τ : ℝ) : ℝ :=
  (param h 1 τ - param h 0 τ) / (param h 2 τ - param h 0 τ)

open Classical in
/-- The ratio, continued by zero outside the band. -/
def ratio (h : ℝ) : ℝ → ℝ := (Icc (low h) (high h)).piecewise (ratioRaw h) fun _ => 0

/-- The first and the last point do not meet in the band. -/
theorem param_zero_lt_two (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Icc (low h) (high h)) :
    param h 0 τ < param h 2 τ :=
  ((param_mem hh 0 hτ).1.2.trans_lt lowParam_lt_highParam).trans_le (param_mem hh 2 hτ).1.1

/-- The ratio is continuous on the closed band. -/
theorem continuousOn_ratio (hh : 0 < h) : ContinuousOn (ratio h) (Icc (low h) (high h)) := by
  have hraw : ContinuousOn (ratioRaw h) (Icc (low h) (high h)) :=
    ((continuousOn_param hh 1).sub (continuousOn_param hh 0)).div
      ((continuousOn_param hh 2).sub (continuousOn_param hh 0))
      fun τ hτ => (sub_pos.2 (param_zero_lt_two hh hτ)).ne'
  exact hraw.congr fun τ hτ => piecewise_eq_of_mem _ _ _ hτ

/-- The ratio is a measurable function. -/
theorem measurable_ratio (hh : 0 < h) : Measurable (ratio h) := by
  classical
  have hraw : ContinuousOn (ratioRaw h) (Icc (low h) (high h)) :=
    (continuousOn_ratio hh).congr fun τ hτ => (piecewise_eq_of_mem _ _ _ hτ).symm
  exact hraw.measurable_piecewise continuousOn_const measurableSet_Icc

/-- At the bottom of the band the ratio is zero. -/
theorem ratio_low (hh : 0 < h) : ratio h (low h) = 0 := by
  rw [ratio, piecewise_eq_of_mem _ _ _ (left_mem_Icc.2 (band_mem hh).2.1.le), ratioRaw,
    (param_low hh).1, (param_low hh).2, sub_self, zero_div]

/-- At the top of the band the ratio is one. -/
theorem ratio_high (hh : 0 < h) : ratio h (high h) = 1 := by
  have hm := right_mem_Icc.2 (band_mem hh).2.1.le
  rw [ratio, piecewise_eq_of_mem _ _ _ hm, ratioRaw, (param_high hh).1, (param_high hh).2]
  have := param_zero_lt_two hh hm
  rw [(param_high hh).2] at this
  exact div_self (sub_pos.2 this).ne'

/-- The derivative of the ratio. -/
def ratioSlope (h τ : ℝ) : ℝ :=
  ((speed h 1 τ - speed h 0 τ) * (param h 2 τ - param h 0 τ) -
      (param h 1 τ - param h 0 τ) * (speed h 2 τ - speed h 0 τ)) /
    (param h 2 τ - param h 0 τ) ^ 2

/-- Inside the band the ratio has the derivative `ratioSlope`, which is positive. -/
theorem hasDerivAt_ratio (hh : 0 < h) {τ : ℝ} (hτ : τ ∈ Ioo (low h) (high h)) :
    HasDerivAt (ratio h) (ratioSlope h τ) τ ∧ 0 < ratioSlope h τ := by
  have h02 := param_zero_lt_two hh (Ioo_subset_Icc_self hτ)
  constructor
  · have hraw : HasDerivAt (ratioRaw h) (ratioSlope h τ) τ :=
      ((hasDerivAt_param hh 1 hτ).fun_sub (hasDerivAt_param hh 0 hτ)).fun_div
        ((hasDerivAt_param hh 2 hτ).fun_sub (hasDerivAt_param hh 0 hτ)) (sub_pos.2 h02).ne'
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with y hy
    exact piecewise_eq_of_mem _ _ _ hy
  · obtain ⟨s0, s1, s2⟩ := speed_sign hh hτ
    have h01 := param_lt_param hh hτ hτ (show (0 : Fin 3) < 1 by decide)
    have h12 := param_lt_param hh hτ hτ (show (1 : Fin 3) < 2 by decide)
    refine div_pos ?_ (pow_pos (sub_pos.2 h02) 2)
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 (s0.trans s1)),
      mul_pos (sub_pos.2 h01) (sub_pos.2 (s2.trans s1))]

/-! ### The chords of the strand -/

variable (hh : 0 < h)

/-- The height along the tangle is `height`. -/
theorem arcHeight_eq (i : Fin 1) : (TangleB.humpKnot h hh).arcHeight i = height h := rfl

open stringLinkIntegral

/-- The complex coordinate along the strand is an affine function of the parameter and the
height. -/
theorem planar_eq (i : Fin 1) (t : ℝ) :
    planar (TangleB.humpKnot h hh) i t =
      ((1 / 2 + (1 - t) / 2 - height h t / (2 * h) : ℝ) : ℂ) := by
  apply Complex.ext
  · change 1 / 2 + 1 / 4 * sin (2 * π * t) = _
    rw [Complex.ofReal_re, height_eq]
    field_simp
    ring
  · change (0 : ℝ) = _
    rw [Complex.ofReal_im]

/-- The slope of the strand at a point. -/
theorem slope_eq (i : Fin 1) {t : ℝ} (ht : deriv (height h) t ≠ 0) :
    stringLinkIntegral.slope (TangleB.humpKnot h hh) (i, t) =
      ((-(deriv (height h) t)⁻¹ / 2 - 1 / (2 * h) : ℝ) : ℂ) := by
  have hd : HasDerivAt (fun t : ℝ => 1 / 2 + (1 - t) / 2 - height h t / (2 * h))
      (-1 / 2 - deriv (height h) t / (2 * h)) t :=
    ((((hasDerivAt_id' t).const_sub 1).div_const 2).const_add (1 / 2)).sub
      ((hasDerivAt_height h t).differentiableAt.hasDerivAt.div_const _)
  have e : planar (TangleB.humpKnot h hh) i =
      fun t : ℝ => ((1 / 2 + (1 - t) / 2 - height h t / (2 * h) : ℝ) : ℂ) :=
    funext (planar_eq hh i)
  unfold stringLinkIntegral.slope
  rw [e, hd.ofReal_comp.deriv, arcHeight_eq, ← Complex.ofReal_div]
  congr 1
  field_simp

/-- The chord between two pieces at the height `τ`. -/
def chord (h τ : ℝ) (u : Fin 3 × Fin 3) : (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  ((0, param h u.1 τ), (0, param h u.2 τ))

/-- The signed form of the chord between two pieces. -/
def signedForm (h τ : ℝ) (u : Fin 3 × Fin 3) : ℝ :=
  (if u.1 = 1 then 1 else -1) * (if u.2 = 1 then 1 else -1) *
    ((speed h u.1 τ - speed h u.2 τ) / (param h u.1 τ - param h u.2 τ))

/-- The sign of the point of a piece: the middle piece rises. -/
theorem sign_param {τ : ℝ} (hτ : τ ∈ Ioo (low h) (high h)) (k : Fin 3) :
    stringLinkIntegral.sign (TangleB.humpKnot h hh) (0, param h k τ) =
      ((if k = 1 then 1 else -1 : ℝ) : ℂ) := by
  obtain ⟨h0, h1, h2⟩ := deriv_height_param hh hτ
  unfold stringLinkIntegral.sign
  rw [arcHeight_eq]
  fin_cases k <;> simp [h0, h1.not_gt, h2]

/-- The signed chord form of the Kontsevich integral on a chord of the band. -/
theorem sign_mul_chordForm {τ : ℝ} (hτ : τ ∈ Ioo (low h) (high h)) {u : Fin 3 × Fin 3}
    (hu : u.1 < u.2) :
    stringLinkIntegral.sign (TangleB.humpKnot h hh) (chord h τ u).1 *
        stringLinkIntegral.sign (TangleB.humpKnot h hh) (chord h τ u).2 *
        chordForm (TangleB.humpKnot h hh) (chord h τ u) = (signedForm h τ u : ℂ) := by
  obtain ⟨h0, h1, h2⟩ := deriv_height_param hh hτ
  have hne : ∀ k, deriv (height h) (param h k τ) ≠ 0 := by
    intro k
    fin_cases k
    · exact h0.ne
    · exact h1.ne'
    · exact h2.ne
  have hlt := param_lt_param hh hτ hτ hu
  unfold chord chordForm signedForm
  dsimp only
  rw [sign_param hh hτ, sign_param hh hτ, slope_eq hh 0 (hne _), slope_eq hh 0 (hne _),
    planar_eq, planar_eq, (param_mem hh u.1 (Ioo_subset_Icc_self hτ)).2,
    (param_mem hh u.2 (Ioo_subset_Icc_self hτ)).2]
  push_cast
  have hc : (param h u.1 τ : ℂ) - param h u.2 τ ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hlt.ne
  congr 1
  simp only [speed]
  push_cast
  rw [div_eq_div_iff]
  · ring
  · intro hz
    exact hc (by linear_combination (-2 : ℂ) * hz)
  · exact hc

/-- The regular levels of the strand: the heights inside the box other than the two ends of the
band. -/
theorem isRegularLevel_iff (τ : ℝ) :
    IsRegularLevel (TangleB.humpKnot h hh) τ ↔ 0 < τ ∧ τ < h ∧ τ ≠ low h ∧ τ ≠ high h := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, h1, fun he => ?_, fun he => ?_⟩
    · refine h2 0 lowParam ⟨lowParam_mem.1.le, by linarith [lowParam_mem.2]⟩ he.symm ?_
      rw [arcHeight_eq, (hasDerivAt_height h lowParam).deriv]
      have e : 2 * π * lowParam = arccos (-(1 / π)) := by
        unfold lowParam
        field_simp
      rw [e, cos_arccos neg_inv_pi_mem.1.le neg_inv_pi_mem.2.le]
      field_simp
      ring
    · refine h2 0 highParam ⟨by linarith [highParam_mem.1], highParam_mem.2.le⟩ he.symm ?_
      rw [arcHeight_eq, (hasDerivAt_height h highParam).deriv]
      have e : 2 * π * highParam = 2 * π - arccos (-(1 / π)) := by
        unfold highParam lowParam
        field_simp
      rw [e, cos_two_pi_sub, cos_arccos neg_inv_pi_mem.1.le neg_inv_pi_mem.2.le]
      field_simp
      ring
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, h1, fun i s hs hst => ?_⟩
    rw [arcHeight_eq] at hst ⊢
    rcases lt_trichotomy s lowParam with hl | hl | hl
    · exact (deriv_height_neg hh hs.1 hs.2 (Or.inl hl)).ne
    · exact absurd (hl ▸ hst : height h lowParam = τ).symm h2
    rcases lt_trichotomy s highParam with hl' | hl' | hl'
    · exact (deriv_height_pos hh ⟨hl, hl'⟩).ne'
    · exact absurd (hl' ▸ hst : height h highParam = τ).symm h3
    · exact (deriv_height_neg hh hs.1 hs.2 (Or.inr hl')).ne

/-- The chords of a regular level: none outside the band, and inside it the three chords between
the pieces. -/
theorem isChord_iff {τ : ℝ} (hτ : IsRegularLevel (TangleB.humpKnot h hh) τ)
    (q : (Fin 1 × ℝ) × (Fin 1 × ℝ)) :
    IsChord (TangleB.humpKnot h hh) τ q ↔
      τ ∈ Ioo (low h) (high h) ∧ ∃ u : Fin 3 × Fin 3, u.1 < u.2 ∧ q = chord h τ u := by
  obtain ⟨-, -, hlo, hhi⟩ := (isRegularLevel_iff hh τ).1 hτ
  constructor
  · rintro ⟨ha, hb, hha, hhb, hlt⟩
    rw [arcHeight_eq] at hha hhb
    have hlt' : q.1.2 < q.2.2 := by
      rw [Prod.Lex.toLex_lt_toLex] at hlt
      rcases hlt with hlt | hlt
      · exact absurd (Subsingleton.elim q.1.1 q.2.1) hlt.ne
      · exact hlt.2
    have hband : τ ∈ Ioo (low h) (high h) := by
      refine ⟨?_, ?_⟩
      · rcases lt_trichotomy τ (low h) with hc | hc | hc
        · exact absurd (eq_of_height_eq hh ha hb (hha.trans hhb.symm)
            (Or.inl (hha.symm ▸ hc))) hlt'.ne
        · exact absurd hc hlo
        · exact hc
      · rcases lt_trichotomy τ (high h) with hc | hc | hc
        · exact hc
        · exact absurd hc hhi
        · exact absurd (eq_of_height_eq hh ha hb (hha.trans hhb.symm)
            (Or.inr (hha.symm ▸ hc))) hlt'.ne
    obtain ⟨i, hi⟩ := exists_eq_param hh ha
    obtain ⟨j, hj⟩ := exists_eq_param hh hb
    rw [hha] at hi
    rw [hhb] at hj
    refine ⟨hband, (i, j), ?_, Prod.ext (Prod.ext (Subsingleton.elim _ _) hi)
      (Prod.ext (Subsingleton.elim _ _) hj)⟩
    rw [hi, hj] at hlt'
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hij
    · exact absurd (hij ▸ hlt') (lt_irrefl _)
    · exact absurd hlt' (param_lt_param hh hband hband hij).asymm
  · rintro ⟨hband, u, hu, rfl⟩
    have ha := param_mem hh u.1 (Ioo_subset_Icc_self hband)
    have hb := param_mem hh u.2 (Ioo_subset_Icc_self hband)
    refine ⟨⟨(piece_mem u.1).1.trans ha.1.1, ha.1.2.trans (piece_mem u.1).2.2⟩,
      ⟨(piece_mem u.2).1.trans hb.1.1, hb.1.2.trans (piece_mem u.2).2.2⟩, ha.2, hb.2, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, param_lt_param hh hband hband hu⟩

/-! ### Two levels -/

/-- The places of the three points of the upper level among the six points of two levels. -/
def upperRank : Fin 3 → Fin 6 := ![0, 3, 4]

/-- The places of the three points of the lower level among the six points of two levels. -/
def lowerRank : Fin 3 → Fin 6 := ![1, 2, 5]

/-- The place of a foot of a pairing among the six points. -/
def footRank (x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) (f : Fin 2 × Bool) : Fin 6 :=
  if f.1 = 0 then upperRank (bif f.2 then x.1.2 else x.1.1)
  else lowerRank (bif f.2 then x.2.2 else x.2.1)

/-- The feet of a pairing in the order of their places. -/
def feetWord (x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : List (Fin 2 × Bool) :=
  (List.finRange 6).flatMap fun r =>
    ([(0, false), (0, true), (1, false), (1, true)] : List (Fin 2 × Bool)).filter
      fun f => footRank x f = r

/-- The nine pairings, each chord from an earlier to a later piece. -/
def allPairings : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) ×ˢ
    ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3))

/-- The nine pairings are all pairs of chords. -/
theorem mem_allPairings : ∀ x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
    x ∈ allPairings ↔ x.1.1 < x.1.2 ∧ x.2.1 < x.2.2 := by
  decide +kernel

/-- The words of the nine pairings are lists of feet in increasing order of their places. -/
theorem feetWord_pairwise : ∀ x ∈ allPairings,
    (feetWord x).Pairwise (fun f g => footRank x f < footRank x g) ∧ ∀ f, f ∈ feetWord x := by
  decide +kernel

/-- The word of two crossing chords. -/
def crossWord : List (Fin 2 × Bool) := [(0, false), (1, false), (0, true), (1, true)]

/-- The pairings that cross. -/
theorem feetWord_eq_cross_iff : ∀ x ∈ allPairings, feetWord x = crossWord ↔
    x ∈ ({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)) ×ˢ
      ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  decide +kernel

/-- The pairing given by a pair of chords of two levels. -/
def pairing (h : ℝ) (τ : Fin 2 → ℝ) (x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
    Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  ![chord h (τ 0) x.1, chord h (τ 1) x.2]

/-- The six points of two levels in the order of their parameters. -/
def merged (h : ℝ) (τ : Fin 2 → ℝ) : Fin 6 → ℝ :=
  ![param h 0 (τ 0), param h 0 (τ 1), param h 1 (τ 1), param h 1 (τ 0), param h 2 (τ 0),
    param h 2 (τ 1)]

/-- The six points of two levels are met in this order along the strand. -/
theorem strictMono_merged (hh : 0 < h) {τ : Fin 2 → ℝ} (h0 : τ 0 ∈ Ioo (low h) (high h))
    (h1 : τ 1 ∈ Ioo (low h) (high h)) (hlt : τ 1 < τ 0) : StrictMono (merged h τ) := by
  have hm : ∀ k, param h k (τ 1) ∈ Icc (pieceStart k) (pieceEnd k) ∧
      height h (param h k (τ 1)) = τ 1 :=
    fun k => param_mem hh k (Ioo_subset_Icc_self h1)
  have hm' : ∀ k, param h k (τ 0) ∈ Icc (pieceStart k) (pieceEnd k) ∧
      height h (param h k (τ 0)) = τ 0 :=
    fun k => param_mem hh k (Ioo_subset_Icc_self h0)
  have a0 : param h 0 (τ 0) < param h 0 (τ 1) :=
    ((strictAntiOn_first hh).lt_iff_gt (hm 0).1 (hm' 0).1).1 (by rw [(hm 0).2, (hm' 0).2]; exact hlt)
  have a1 : param h 1 (τ 1) < param h 1 (τ 0) :=
    ((strictMonoOn_middle hh).lt_iff_lt (hm 1).1 (hm' 1).1).1
      (by rw [(hm 1).2, (hm' 1).2]; exact hlt)
  have a2 : param h 2 (τ 0) < param h 2 (τ 1) :=
    ((strictAntiOn_last hh).lt_iff_gt (hm 2).1 (hm' 2).1).1 (by rw [(hm 2).2, (hm' 2).2]; exact hlt)
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> simp [merged]
  · exact a0
  · exact param_lt_param hh h1 h1 (by decide)
  · exact a1
  · exact param_lt_param hh h0 h0 (by decide)
  · exact a2

/-- The parameter of a foot of a pairing is the point at its place. -/
theorem foot_pairing (τ : Fin 2 → ℝ) (x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3))
    (f : Fin 2 × Bool) : (foot (pairing h τ x) f).2 = merged h τ (footRank x f) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := x
  obtain ⟨j, s⟩ := f
  fin_cases j <;> cases s <;> simp [foot, pairing, chord, footRank]
  · fin_cases a <;> rfl
  · fin_cases b <;> rfl
  · fin_cases c <;> rfl
  · fin_cases d <;> rfl

/-- A pairing of two levels of the band has one diagram, given by its word. -/
theorem isFeetOf_pairing_iff (hh : 0 < h) {τ : Fin 2 → ℝ} (h0 : τ 0 ∈ Ioo (low h) (high h))
    (h1 : τ 1 ∈ Ioo (low h) (high h)) (hlt : τ 1 < τ 0)
    {x : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)} (hx : x ∈ allPairings)
    (W : Fin 1 → List (Fin 2 × Bool)) :
    IsFeetOf (pairing h τ x) W ↔ W = fun _ => feetWord x := by
  obtain ⟨hpw, hmem⟩ := feetWord_pairwise x hx
  have hm := strictMono_merged hh h0 h1 hlt
  have key : IsFeetOf (pairing h τ x) fun _ => feetWord x := fun i =>
    ⟨hpw.imp fun hfg => by rw [foot_pairing, foot_pairing]; exact hm hfg,
      fun f => ⟨fun _ => Subsingleton.elim _ _, fun _ => hmem f⟩⟩
  refine ⟨fun hW => funext fun i => ?_, fun e => e ▸ key⟩
  have hnd : ∀ l : List (Fin 2 × Bool),
      l.Pairwise (fun f g => (foot (pairing h τ x) f).2 < (foot (pairing h τ x) g).2) → l.Nodup :=
    fun l hl => hl.imp fun {f g} hfg e => absurd (e ▸ hfg) (lt_irrefl _)
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.asymm) (hW i).1 (key i).1
    ((List.perm_ext_iff_of_nodup (hnd _ (hW i).1) (hnd _ (key i).1)).2 fun f => ?_)
  rw [(hW i).2 f, (key i).2 f]

/-- A pair of chords at two regular levels whose diagram is `W` is one of the nine pairings with
this word, both levels in the band. -/
theorem exists_pairing {τ : Fin 2 → ℝ} (hlt : τ 1 < τ 0)
    (hreg : ∀ j, IsRegularLevel (TangleB.humpKnot h hh) (τ j))
    {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hP : ∀ j, IsChord (TangleB.humpKnot h hh) (τ j) (P j))
    {W : Fin 1 → List (Fin 2 × Bool)} (hW : IsFeetOf P W) :
    τ 0 ∈ Ioo (low h) (high h) ∧ τ 1 ∈ Ioo (low h) (high h) ∧
      ∃ x ∈ allPairings, P = pairing h τ x ∧ W = fun _ => feetWord x := by
  obtain ⟨h0, u, hu, hPu⟩ := (isChord_iff hh (hreg 0) _).1 (hP 0)
  obtain ⟨h1, v, hv, hPv⟩ := (isChord_iff hh (hreg 1) _).1 (hP 1)
  have e : P = pairing h τ (u, v) := by
    funext j
    fin_cases j
    · exact hPu
    · exact hPv
  refine ⟨h0, h1, (u, v), (mem_allPairings _).2 ⟨hu, hv⟩, e, ?_⟩
  rw [e] at hW
  exact (isFeetOf_pairing_iff hh h0 h1 hlt ((mem_allPairings _).2 ⟨hu, hv⟩) W).1 hW

/-- Only the words of the nine pairings have a coefficient in degree two. -/
theorem coefficient_eq_zero {W : Fin 1 → List (Fin 2 × Bool)}
    (hW : ∀ x ∈ allPairings, W ≠ fun _ => feetWord x) :
    coefficient (TangleB.humpKnot h hh) 2 W = 0 := by
  unfold coefficient
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  rintro τ ⟨hanti, hreg⟩
  refine finsum_mem_eq_zero_of_forall_eq_zero ?_
  rintro P ⟨hP, hPW⟩
  obtain ⟨-, -, x, hx, -, e⟩ := exists_pairing hh (hanti (by decide)) hreg hP hPW
  exact absurd e (hW x hx)

/-- The sum over the pairings that cross is minus the product of the two logarithmic
derivatives. -/
theorem finsum_cross {τ : Fin 2 → ℝ} (h0 : τ 0 ∈ Ioo (low h) (high h))
    (h1 : τ 1 ∈ Ioo (low h) (high h)) (hlt : τ 1 < τ 0) :
    (∑ᶠ P ∈ {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
        (∀ j, IsChord (TangleB.humpKnot h hh) (τ j) (P j)) ∧ IsFeetOf P fun _ => crossWord},
      ∏ j, (stringLinkIntegral.sign (TangleB.humpKnot h hh) (P j).1 *
        stringLinkIntegral.sign (TangleB.humpKnot h hh) (P j).2 *
        chordForm (TangleB.humpKnot h hh) (P j))) =
      ((-(ratioSlope h (τ 0) / ratio h (τ 0) *
        (ratioSlope h (τ 1) / (1 - ratio h (τ 1)))) : ℝ) : ℂ) := by
  have hreg : ∀ j, IsRegularLevel (TangleB.humpKnot h hh) (τ j) := by
    obtain ⟨b0, -, b2⟩ := band_mem hh
    rw [Fin.forall_fin_two]
    exact ⟨(isRegularLevel_iff hh _).2 ⟨b0.trans h0.1, h0.2.trans b2, h0.1.ne', h0.2.ne⟩,
      (isRegularLevel_iff hh _).2 ⟨b0.trans h1.1, h1.2.trans b2, h1.1.ne', h1.2.ne⟩⟩
  set C : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
    ({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)) ×ˢ ({(0, 2), (1, 2)} : Finset (Fin 3 × Fin 3))
    with hC
  have hsub : ∀ x ∈ C, x ∈ allPairings := by decide +kernel
  have hset : {P : Fin 2 → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
      (∀ j, IsChord (TangleB.humpKnot h hh) (τ j) (P j)) ∧ IsFeetOf P fun _ => crossWord} =
        pairing h τ '' (C : Set ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))) := by
    ext P
    constructor
    · rintro ⟨hP, hPW⟩
      obtain ⟨-, -, x, hx, e, hw⟩ := exists_pairing hh hlt hreg hP hPW
      exact ⟨x, (feetWord_eq_cross_iff x hx).1 (congrFun hw 0).symm, e.symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' := hsub x hx
      refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
      · exact (isChord_iff hh (hreg 0) _).2 ⟨h0, x.1, ((mem_allPairings x).1 hx').1, rfl⟩
      · exact (isChord_iff hh (hreg 1) _).2 ⟨h1, x.2, ((mem_allPairings x).1 hx').2, rfl⟩
      · rw [isFeetOf_pairing_iff hh h0 h1 hlt hx', (feetWord_eq_cross_iff x hx').2 hx]
  have hinj : InjOn (pairing h τ) (C : Set ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))) := by
    intro x hx y hy e
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    all_goals by_contra hne
    all_goals rcases lt_or_gt_of_ne hne with hl | hl
    all_goals
      first
        | exact absurd (congrArg (fun P => (P 0).1.2) e) (param_lt_param hh h0 h0 hl).ne
        | exact absurd (congrArg (fun P => (P 0).1.2) e) (param_lt_param hh h0 h0 hl).ne'
        | exact absurd (congrArg (fun P => (P 0).2.2) e) (param_lt_param hh h0 h0 hl).ne
        | exact absurd (congrArg (fun P => (P 0).2.2) e) (param_lt_param hh h0 h0 hl).ne'
        | exact absurd (congrArg (fun P => (P 1).1.2) e) (param_lt_param hh h1 h1 hl).ne
        | exact absurd (congrArg (fun P => (P 1).1.2) e) (param_lt_param hh h1 h1 hl).ne'
        | exact absurd (congrArg (fun P => (P 1).2.2) e) (param_lt_param hh h1 h1 hl).ne
        | exact absurd (congrArg (fun P => (P 1).2.2) e) (param_lt_param hh h1 h1 hl).ne'
  rw [hset, finsum_mem_image hinj, finsum_mem_coe_finset]
  have hterm : ∀ x ∈ C, (∏ j, (stringLinkIntegral.sign (TangleB.humpKnot h hh) (pairing h τ x j).1 *
      stringLinkIntegral.sign (TangleB.humpKnot h hh) (pairing h τ x j).2 *
      chordForm (TangleB.humpKnot h hh) (pairing h τ x j))) =
        ((signedForm h (τ 0) x.1 * signedForm h (τ 1) x.2 : ℝ) : ℂ) := by
    intro x hx
    obtain ⟨hu, hv⟩ := (mem_allPairings x).1 (hsub x hx)
    rw [Fin.prod_univ_two]
    change stringLinkIntegral.sign _ (chord h (τ 0) x.1).1 * _ * _ *
      (stringLinkIntegral.sign _ (chord h (τ 1) x.2).1 * _ * _) = _
    rw [Complex.ofReal_mul, ← sign_mul_chordForm hh h0 hu, ← sign_mul_chordForm hh h1 hv]
    rfl
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hC, Finset.sum_product,
    ← Finset.sum_mul_sum, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  congr 1
  have hp : ∀ σ ∈ Ioo (low h) (high h), ratio h σ = ratioRaw h σ := fun σ hσ =>
    piecewise_eq_of_mem _ _ _ (Ioo_subset_Icc_self hσ)
  rw [hp _ h0, hp _ h1]
  have a01 := sub_ne_zero.2 (param_lt_param hh h0 h0 (show (0 : Fin 3) < 1 by decide)).ne'
  have a02 := sub_ne_zero.2 (param_lt_param hh h0 h0 (show (0 : Fin 3) < 2 by decide)).ne'
  have b02 := sub_ne_zero.2 (param_lt_param hh h1 h1 (show (0 : Fin 3) < 2 by decide)).ne'
  have b12 := sub_ne_zero.2 (param_lt_param hh h1 h1 (show (1 : Fin 3) < 2 by decide)).ne'
  have b20 := sub_ne_zero.2 (param_lt_param hh h1 h1 (show (0 : Fin 3) < 2 by decide)).ne
  have b21 := sub_ne_zero.2 (param_lt_param hh h1 h1 (show (1 : Fin 3) < 2 by decide)).ne
  have a10 := sub_ne_zero.2 (param_lt_param hh h0 h0 (show (0 : Fin 3) < 1 by decide)).ne
  have a20 := sub_ne_zero.2 (param_lt_param hh h0 h0 (show (0 : Fin 3) < 2 by decide)).ne
  have upper : signedForm h (τ 0) (0, 1) + signedForm h (τ 0) (0, 2) =
      -(ratioSlope h (τ 0) / ratioRaw h (τ 0)) := by
    simp only [signedForm, ratioSlope, ratioRaw]
    simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
    field_simp
    ring
  have lower : signedForm h (τ 1) (0, 2) + signedForm h (τ 1) (1, 2) =
      ratioSlope h (τ 1) / (1 - ratioRaw h (τ 1)) := by
    have e : 1 - ratioRaw h (τ 1) =
        (param h 2 (τ 1) - param h 1 (τ 1)) / (param h 2 (τ 1) - param h 0 (τ 1)) := by
      rw [ratioRaw, eq_div_iff b02, sub_mul, div_mul_cancel₀ _ b02]
      ring
    rw [e]
    simp only [signedForm, ratioSlope]
    simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
    field_simp
    ring
  rw [upper, lower]
  ring

/-- The coefficient of two crossing chords on the S-shaped strand is `1/24`, as for the closed
hump. -/
theorem coefficient_crossWord :
    coefficient (TangleB.humpKnot h hh) 2 (fun _ => crossWord) = 1 / 24 := by
  obtain ⟨b0, b1, b2⟩ := band_mem hh
  unfold coefficient
  set D := {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel (TangleB.humpKnot h hh) (τ j)}
    with hD
  set B := {τ : Fin 2 → ℝ | low h < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < high h} with hB
  have hDm : MeasurableSet D := by
    have e : D = {τ : Fin 2 → ℝ | τ 1 < τ 0} ∩
        ⋂ j, (fun τ : Fin 2 → ℝ => τ j) ⁻¹' (Ioo 0 h ∩ {low h}ᶜ ∩ {high h}ᶜ) := by
      ext τ
      simp [hD, Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one, isRegularLevel_iff hh, and_assoc]
    rw [e]
    exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      (MeasurableSet.iInter fun j => (measurable_pi_apply j)
        ((measurableSet_Ioo.inter (measurableSet_singleton _).compl).inter
          (measurableSet_singleton _).compl))
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
        (measurableSet_lt (measurable_pi_apply 0) measurable_const))
  have hsub : B ⊆ D := by
    rintro τ ⟨h1, hlt, h0⟩
    refine ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one]
      exact hlt
    · exact (isRegularLevel_iff hh _).2
        ⟨by linarith, by linarith, by linarith, h0.ne⟩
    · exact (isRegularLevel_iff hh _).2
        ⟨by linarith, by linarith, h1.ne', by linarith⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDm hsub ?_,
    setIntegral_congr_fun hBm (fun τ hτ => finsum_cross hh ⟨hτ.1.trans hτ.2.1, hτ.2.2⟩
      ⟨hτ.1, hτ.2.1.trans hτ.2.2⟩ hτ.2.1),
    integral_complex_ofReal, integral_neg]
  · have hslope : ∀ τ ∈ B, ratioSlope h (τ 0) / ratio h (τ 0) *
        (ratioSlope h (τ 1) / (1 - ratio h (τ 1))) =
          deriv (ratio h) (τ 0) / ratio h (τ 0) *
            (deriv (ratio h) (τ 1) / (1 - ratio h (τ 1))) := by
      intro τ hτ
      rw [(hasDerivAt_ratio hh ⟨hτ.1.trans hτ.2.1, hτ.2.2⟩).1.deriv,
        (hasDerivAt_ratio hh ⟨hτ.1, hτ.2.1.trans hτ.2.2⟩).1.deriv]
    rw [setIntegral_congr_fun hBm hslope, hB,
      integral_triangle_fin_two b1 (measurable_ratio hh) (measurable_deriv _)
        (continuousOn_ratio hh) (fun x hx => (hasDerivAt_ratio hh hx).1.differentiableAt.hasDerivAt)
        (fun x hx => by
          rw [(hasDerivAt_ratio hh hx).1.deriv]
          exact (hasDerivAt_ratio hh hx).2)
        (ratio_low hh) (ratio_high hh)]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    field_simp
    rw [Complex.I_sq]
    ring
  · rintro τ ⟨⟨hanti, hreg⟩, hnot⟩
    refine finsum_mem_eq_zero_of_forall_eq_zero ?_
    rintro P ⟨hP, hPW⟩
    obtain ⟨h0, h1, -⟩ := exists_pairing hh (hanti (by decide)) hreg hP hPW
    exact absurd ⟨h1.1, hanti (by decide), h0.2⟩ hnot

end HumpStrand

end Kontsevich

end
