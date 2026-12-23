/-
The horizontal chords of descending strands in the plane `y = 0`, the logarithmic derivative of
the distance of two strands, and its integrals over the levels and over the pairs of levels.
-/
import Canon.Lemmas.Tangle.PlanarStrands
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Prod.Lex

/-!
# The horizontal chords of descending strands in the plane `y = 0`

The strands of `TangleB.planarStrands` descend at constant speed in the plane `y = 0`, the
`i`-th one with the real position `x i`.  This file collects what the Kontsevich integral needs
to know about these curves: the complex coordinate and the height along the strands with their
derivatives, the horizontal chords at each level, the logarithmic derivative of the distance of
two strands as a function of the height with its integral over the levels, and the integrals of
products of functions of one level over the pairs of decreasing levels when the two functions
live in separate ranges of heights.

## Main definitions

* `Kontsevich.levelForm`: the coefficient of `dt` in `d log (x i - x i')` at a level.
* `Kontsevich.chordWord`: the words of the feet of one chord between two strands.

## Main results

* `TangleB.planarStrands_chord_iff`: the horizontal chords.
* `TangleB.planarStrands_chordForm`: the form of a chord.
* `Kontsevich.integral_levelForm`: the integral of the form of a chord over the levels.
* `Kontsevich.setIntegral_level_comp`: the integral over the families of one level.
* `Kontsevich.setIntegral_two_levels_mul_of_separated`,
  `Kontsevich.setIntegral_two_levels_eq_zero_of_separated`: the integral over the pairs of
  decreasing levels of a product of a function of the upper level and a function of the lower
  level, when one lives above a height `c` and the other below it.
* `Kontsevich.levelForm_shearPosition_zero_one`, `Kontsevich.levelForm_shearPosition_one_two`,
  `Kontsevich.integral_levelForm_shearStrands`, `Kontsevich.integral_levelForm_shearUpper`,
  `Kontsevich.integral_levelForm_shearLower`: the forms of the three strands that move one after
  the other, and their integrals over the levels.
-/

open Set MeasureTheory

noncomputable section

namespace Kontsevich

/-- The coefficient of `dt` in `d log (x i - x i')` at the height `τ` of the strands with the
positions `x` that descend at constant speed through the height `h`, the height `τ` being
reached at the time `1 - τ / h`. -/
def levelForm {n : ℕ} (h : ℝ) (x : Fin n → ℝ → ℝ) (i i' : Fin n) (τ : ℝ) : ℝ :=
  (deriv (x i) (1 - τ / h) - deriv (x i') (1 - τ / h)) / -h /
    (x i (1 - τ / h) - x i' (1 - τ / h))

/-- The family of words of the chord diagram with one chord, from the strand `i` to the strand
`i'`: the first foot of the chord on the strand `i`, the second on the strand `i'`. -/
def chordWord {n : ℕ} (i i' : Fin n) : Fin n → List (Fin 1 × Bool) :=
  fun k => if k = i then [(0, false)] else if k = i' then [(0, true)] else []

/-- The chord from the strand `0` to the strand `1` on three strands. -/
theorem chordWord_zero_one : chordWord (0 : Fin 3) 1 = ![[(0, false)], [(0, true)], []] := by
  funext k
  fin_cases k <;> rfl

/-- The chord from the strand `1` to the strand `2` on three strands. -/
theorem chordWord_one_two : chordWord (1 : Fin 3) 2 = ![[], [(0, false)], [(0, true)]] := by
  funext k
  fin_cases k <;> rfl

end Kontsevich

namespace TangleB

open Kontsevich

variable {n : ℕ} (h : ℝ) (hh : 0 < h) {x : Fin n → ℝ → ℝ} (hx : IsStrandPositions x)

/-- The height along a strand of `TangleB.planarStrands` decreases at constant speed. -/
theorem planarStrands_arc_height (i : Fin n) (s : ℝ) :
    ((planarStrands h hh x hx).arc i s).2.2 = h * (1 - s) :=
  rfl

/-- The derivative of the height along a strand of `TangleB.planarStrands`. -/
theorem hasDerivAt_planarStrands_height (i : Fin n) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((planarStrands h hh x hx).arc i s).2.2) (-h) s :=
  (((hasDerivAt_id' s).const_sub 1).const_mul h).congr_deriv (by ring)

/-- The complex coordinate `x + i y` along a strand of `TangleB.planarStrands` is the position
of the strand. -/
theorem planarStrands_planar (i : Fin n) (s : ℝ) :
    (⟨((planarStrands h hh x hx).arc i s).1, ((planarStrands h hh x hx).arc i s).2.1⟩ : ℂ) =
      (x i s : ℂ) :=
  rfl

/-- The derivative of the complex coordinate along a strand of `TangleB.planarStrands`. -/
theorem hasDerivAt_planarStrands_planar (i : Fin n) (s : ℝ) :
    HasDerivAt (fun s : ℝ =>
        (⟨((planarStrands h hh x hx).arc i s).1, ((planarStrands h hh x hx).arc i s).2.1⟩ : ℂ))
      ((deriv (x i) s : ℝ) : ℂ) s :=
  (hx.hasDerivAt i s).ofReal_comp

/-- The coefficient of `dt` in `(dz - dz') / (z - z')` for the points of two strands of
`TangleB.planarStrands` at the height `τ`, both moving with the height: the derivatives with
respect to the parameter divided by the derivative `-h` of the height, over the difference of
the complex coordinates. -/
theorem planarStrands_chordForm (i i' : Fin n) (τ : ℝ) :
    (((deriv (x i) (1 - τ / h) : ℝ) : ℂ) / ((-h : ℝ) : ℂ) -
        ((deriv (x i') (1 - τ / h) : ℝ) : ℂ) / ((-h : ℝ) : ℂ)) /
      ((⟨((planarStrands h hh x hx).arc i (1 - τ / h)).1,
          ((planarStrands h hh x hx).arc i (1 - τ / h)).2.1⟩ : ℂ) -
        ⟨((planarStrands h hh x hx).arc i' (1 - τ / h)).1,
          ((planarStrands h hh x hx).arc i' (1 - τ / h)).2.1⟩) =
      (levelForm h x i i' τ : ℂ) := by
  rw [planarStrands_planar, planarStrands_planar]
  unfold levelForm
  push_cast
  ring

/-- The horizontal chords of `TangleB.planarStrands` at the height `τ`: a pair of points of the
strands at that height, listed in the lexicographic order, consists of the points of parameter
`1 - τ / h` of two strands, the strand with the smaller number being listed first. -/
theorem planarStrands_chord_iff (τ : ℝ) (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    (q.1.2 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 ∧
        ((planarStrands h hh x hx).arc q.1.1 q.1.2).2.2 = τ ∧
        ((planarStrands h hh x hx).arc q.2.1 q.2.2).2.2 = τ ∧ toLex q.1 < toLex q.2) ↔
      τ ∈ Icc (0 : ℝ) h ∧ q.1.2 = 1 - τ / h ∧ q.2.2 = 1 - τ / h ∧ q.1.1 < q.2.1 := by
  simp only [planarStrands_arc_height]
  constructor
  · rintro ⟨h1, -, h3, h4, h5⟩
    have e1 : q.1.2 = 1 - τ / h := by
      rw [← h3]
      field_simp
      ring
    have e2 : q.2.2 = 1 - τ / h := by
      rw [← h4]
      field_simp
      ring
    refine ⟨?_, e1, e2, ?_⟩
    · rw [← h3]
      exact ⟨mul_nonneg hh.le (by linarith [h1.2]), by nlinarith [h1.1]⟩
    · rw [Prod.Lex.toLex_lt_toLex] at h5
      rcases h5 with h5 | ⟨-, h5⟩
      · exact h5
      · rw [e1, e2] at h5
        exact absurd h5 (lt_irrefl _)
  · rintro ⟨hτ, e1, e2, h6⟩
    have hs : 1 - τ / h ∈ Icc (0 : ℝ) 1 := by
      constructor
      · rw [sub_nonneg, div_le_one hh]
        exact hτ.2
      · have := div_nonneg hτ.1 hh.le
        linarith
    have hv : h * (1 - (1 - τ / h)) = τ := by
      field_simp
      ring
    refine ⟨e1 ▸ hs, e2 ▸ hs, by rw [e1, hv], by rw [e2, hv], ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl h6

end TangleB

namespace Kontsevich

open TangleB

section Form

variable {n : ℕ} (h : ℝ) {x : Fin n → ℝ → ℝ}

/-- The form of the chord between two descending strands is the derivative of the logarithm of
the distance of the strands, as a function of the height. -/
theorem hasDerivAt_log_sub (hh : 0 < h) (hx : IsStrandPositions x) {i i' : Fin n}
    (hii' : i < i') {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) h) :
    HasDerivAt (fun τ : ℝ => Real.log (x i' (1 - τ / h) - x i (1 - τ / h)))
      (levelForm h x i i' τ) τ := by
  have hs : 1 - τ / h ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hh]
      exact hτ.2
    · have := div_nonneg hτ.1 hh.le
      linarith
  have hpos : 0 < x i' (1 - τ / h) - x i (1 - τ / h) := sub_pos.2 (hx.strictMono _ hs hii')
  have h1 : HasDerivAt (fun τ : ℝ => 1 - τ / h) (-(1 / h)) τ :=
    ((hasDerivAt_id' τ).div_const h).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ => x i' s - x i s)
      (deriv (x i') (1 - τ / h) - deriv (x i) (1 - τ / h)) (1 - τ / h) :=
    (hx.hasDerivAt i' _).sub (hx.hasDerivAt i _)
  have h3 := h2.comp τ h1
  have h4 : HasDerivAt (fun τ : ℝ => x i' (1 - τ / h) - x i (1 - τ / h))
      ((deriv (x i') (1 - τ / h) - deriv (x i) (1 - τ / h)) * -(1 / h)) τ := h3
  refine (h4.log hpos.ne').congr_deriv ?_
  unfold levelForm
  have hne : x i (1 - τ / h) - x i' (1 - τ / h) ≠ 0 := by linarith
  rw [div_div, div_eq_div_iff hpos.ne' (mul_ne_zero (neg_ne_zero.2 hh.ne') hne)]
  field_simp
  ring

/-- The form of a chord between two descending strands is continuous on the levels of the
box. -/
theorem continuousOn_levelForm (hh : 0 < h) (hx : IsStrandPositions x) {i i' : Fin n}
    (hii' : i < i') : ContinuousOn (levelForm h x i i') (Icc (0 : ℝ) h) := by
  have hc : Continuous fun τ : ℝ => 1 - τ / h := continuous_const.sub (continuous_id.div_const h)
  have hd : ∀ k, Continuous fun τ : ℝ => deriv (x k) (1 - τ / h) := fun k =>
    ((hx.contDiff k).continuous_deriv (by simp)).comp hc
  have hv : ∀ k, Continuous fun τ : ℝ => x k (1 - τ / h) := fun k =>
    (hx.contDiff k).continuous.comp hc
  refine ContinuousOn.div ((((hd i).sub (hd i')).div_const (-h)).continuousOn)
    ((hv i).sub (hv i')).continuousOn fun τ hτ => ?_
  have hs : 1 - τ / h ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [sub_nonneg, div_le_one hh]
      exact hτ.2
    · have := div_nonneg hτ.1 hh.le
      linarith
  have := hx.strictMono _ hs hii'
  simp only at this
  linarith

/-- **The integral of the form of a chord over the levels.**  The integral of
`d log (x i - x i')` over the levels of the box is `log d₀ - log d₁`, where `d₀` and `d₁` are
the distances of the two strands at the top and at the bottom of the box. -/
theorem integral_levelForm (hh : 0 < h) (hx : IsStrandPositions x) {i i' : Fin n}
    (hii' : i < i') :
    ∫ τ in Ioo (0 : ℝ) h, (levelForm h x i i' τ : ℂ) =
      ((Real.log (x i' 0 - x i 0) - Real.log (x i' 1 - x i 1) : ℝ) : ℂ) := by
  rw [integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ => Real.log (x i' (1 - τ / h) - x i (1 - τ / h)))
      (fun τ hτ => hasDerivAt_log_sub h hh hx hii' (by rwa [uIcc_of_le hh.le] at hτ))
      ((continuousOn_levelForm h hh hx hii').intervalIntegrable_of_Icc hh.le)]
  simp [div_self hh.ne']

end Form

section Levels

variable (h : ℝ)

/-- The integral over the families of one level strictly between `0` and `h` of a function of
that level. -/
theorem setIntegral_level_comp {S : Set (Fin 1 → ℝ)} (hS : ∀ τ, τ ∈ S ↔ 0 < τ 0 ∧ τ 0 < h)
    {F : (Fin 1 → ℝ) → ℂ} {g : ℝ → ℂ} (hF : ∀ τ ∈ S, F τ = g (τ 0)) :
    ∫ τ in S, F τ = ∫ t in Ioo (0 : ℝ) h, g t := by
  have hSe : S = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioo 0 h := Set.ext hS
  have hmeas : MeasurableSet S := by
    rw [hSe]
    exact (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable measurableSet_Ioo
  rw [setIntegral_congr_fun hmeas hF, hSe]
  exact (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) g (Ioo 0 h)

variable {S : Set (Fin 2 → ℝ)} (hS : ∀ τ, τ ∈ S ↔ τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h)
include hS

/-- The pairs of decreasing levels strictly between `0` and `h` form a measurable set. -/
theorem measurableSet_two_levels : MeasurableSet S := by
  have hSe : S = {τ : Fin 2 → ℝ | τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h} := Set.ext hS
  rw [hSe]
  exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const))

/-- **Two levels in separate ranges of heights.**  Over the pairs of levels `h > τ 0 > τ 1 > 0`,
the integral of the product of a function of the upper level that vanishes up to the height `c`
and a function of the lower level that vanishes from the height `c` on is the product of the
integrals of the two functions over the levels: the condition `τ 0 > τ 1` holds wherever the
product is not zero. -/
theorem setIntegral_two_levels_mul_of_separated {F : (Fin 2 → ℝ) → ℂ} {f g : ℝ → ℂ}
    (hF : ∀ τ ∈ S, F τ = f (τ 0) * g (τ 1)) {c : ℝ} (hf : ∀ t, t ≤ c → f t = 0)
    (hg : ∀ t, c ≤ t → g t = 0) :
    ∫ τ in S, F τ = (∫ t in Ioo (0 : ℝ) h, f t) * ∫ t in Ioo (0 : ℝ) h, g t := by
  rw [setIntegral_congr_fun (measurableSet_two_levels h hS) hF]
  have hsub : S ⊆ MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h) := by
    intro τ hτ
    obtain ⟨h10, h1, h0⟩ := (hS τ).1 hτ
    exact ⟨⟨h1.trans h10, h0⟩, h1, h10.trans h0⟩
  have hzero : ∀ τ ∈ MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h) \ S,
      f (τ 0) * g (τ 1) = 0 := by
    rintro τ ⟨⟨⟨-, h0'⟩, h1, -⟩, hτ⟩
    have h0' : τ 0 < h := h0'
    have h1 : 0 < τ 1 := h1
    have hle : τ 0 ≤ τ 1 := by
      by_contra hlt
      exact hτ ((hS τ).2 ⟨not_le.1 hlt, h1, h0'⟩)
    rcases le_total (τ 0) c with hc | hc
    · rw [hf _ hc, zero_mul]
    · rw [hg _ (hc.trans hle), mul_zero]
  have hQ : MeasurableSet
      (MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h) : Set (Fin 2 → ℝ)) :=
    MeasurableEquiv.finTwoArrow.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ hsub hzero]
  have h3 := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun z : ℝ × ℝ => f z.1 * g z.2)
    (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h)
  have h4 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    f g (Ioo (0 : ℝ) h) (Ioo (0 : ℝ) h)
  rw [← Measure.volume_eq_prod] at h4
  exact h3.trans h4

/-- Over the pairs of levels `h > τ 0 > τ 1 > 0`, the integral of the product of a function of
the upper level that vanishes from the height `c` on and a function of the lower level that
vanishes up to the height `c` is zero: the product vanishes at every such pair. -/
theorem setIntegral_two_levels_eq_zero_of_separated {F : (Fin 2 → ℝ) → ℂ} {f g : ℝ → ℂ}
    (hF : ∀ τ ∈ S, F τ = g (τ 0) * f (τ 1)) {c : ℝ} (hf : ∀ t, t ≤ c → f t = 0)
    (hg : ∀ t, c ≤ t → g t = 0) : ∫ τ in S, F τ = 0 := by
  rw [setIntegral_congr_fun (measurableSet_two_levels h hS) hF]
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
  obtain ⟨h10, -, -⟩ := (hS τ).1 hτ
  rcases le_total (τ 0) c with hc | hc
  · rw [hf _ (h10.le.trans hc), mul_zero]
  · rw [hg _ hc, zero_mul]

end Levels

/-! ### Three strands that move one after the other -/

section Shear

variable (h : ℝ)

/-- The strands `0` and `1` of `TangleB.shearStrands` keep their distance in the lower half of
the box: there the form of their chord vanishes. -/
theorem levelForm_shearPosition_zero_one (hh : 0 < h) {τ : ℝ} (hτ : τ ≤ h) :
    levelForm (2 * h) shearPosition 0 1 τ = 0 := by
  have hs : 1 / 2 ≤ 1 - τ / (2 * h) := by
    have : τ / (2 * h) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  unfold levelForm
  rw [deriv_shearPosition_zero hs, deriv_shearPosition_one]
  simp

/-- The strands `1` and `2` of `TangleB.shearStrands` keep their distance in the upper half of
the box: there the form of their chord vanishes. -/
theorem levelForm_shearPosition_one_two (hh : 0 < h) {τ : ℝ} (hτ : h ≤ τ) :
    levelForm (2 * h) shearPosition 1 2 τ = 0 := by
  have hs : 1 - τ / (2 * h) ≤ 1 / 2 := by
    have : 1 / 2 ≤ τ / (2 * h) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  unfold levelForm
  rw [deriv_shearPosition_one, deriv_shearPosition_two hs]
  simp

/-- The integrals over the levels of the forms of the chords between the strands `0` and `1`
and between the strands `1` and `2` of `TangleB.shearStrands`: `log (3/2)`, the distance falling
from `3/8` to `1/4`, and `-log 2`, the distance growing from `1/8` to `1/4`. -/
theorem integral_levelForm_shearStrands (hh : 0 < h) :
    ∫ τ in Ioo (0 : ℝ) (2 * h), (levelForm (2 * h) shearPosition 0 1 τ : ℂ) =
        (Real.log (3 / 2) : ℝ) ∧
      ∫ τ in Ioo (0 : ℝ) (2 * h), (levelForm (2 * h) shearPosition 1 2 τ : ℂ) =
        -(Real.log 2 : ℝ) := by
  constructor
  · rw [integral_levelForm (2 * h) (mul_pos two_pos hh) isStrandPositions_shearPosition
      (by decide : (0 : Fin 3) < 1)]
    congr 1
    simp only [shearPosition_zero, shearPosition_one]
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1),
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_levelForm (2 * h) (mul_pos two_pos hh) isStrandPositions_shearPosition
      (by decide : (1 : Fin 3) < 2), ← Complex.ofReal_neg]
    congr 1
    simp only [shearPosition_one, shearPosition_two]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) * 0 - 1 ≤ 0),
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
    norm_num

/-- The integrals over the levels of the forms of the chords between the strands `0` and `1`
and between the strands `1` and `2` of the upper half `TangleB.shearUpper`: `log (3/2)` and
zero. -/
theorem integral_levelForm_shearUpper (hh : 0 < h) :
    ∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => shearPosition i (t / 2)) 0 1 τ : ℂ) =
        (Real.log (3 / 2) : ℝ) ∧
      ∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => shearPosition i (t / 2)) 1 2 τ : ℂ) =
        0 := by
  constructor
  · rw [integral_levelForm h hh isStrandPositions_shearPosition.upper
      (by decide : (0 : Fin 3) < 1)]
    congr 1
    simp only [shearPosition_zero, shearPosition_one]
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_levelForm h hh isStrandPositions_shearPosition.upper
      (by decide : (1 : Fin 3) < 2)]
    simp only [shearPosition_one, shearPosition_two]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) * (0 / 2) - 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) * (1 / 2) - 1 ≤ 0)]
    simp

/-- The integrals over the levels of the forms of the chords between the strands `0` and `1`
and between the strands `1` and `2` of the lower half `TangleB.shearLower`: zero and
`-log 2`. -/
theorem integral_levelForm_shearLower (hh : 0 < h) :
    ∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => shearPosition i ((t + 1) / 2)) 0 1 τ : ℂ) =
        0 ∧
      ∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => shearPosition i ((t + 1) / 2)) 1 2 τ : ℂ) =
        -(Real.log 2 : ℝ) := by
  constructor
  · rw [integral_levelForm h hh isStrandPositions_shearPosition.lower
      (by decide : (0 : Fin 3) < 1)]
    simp only [shearPosition_zero, shearPosition_one]
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * ((0 + 1) / 2)),
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * ((1 + 1) / 2))]
    simp
  · rw [integral_levelForm h hh isStrandPositions_shearPosition.lower
      (by decide : (1 : Fin 3) < 2), ← Complex.ofReal_neg]
    congr 1
    simp only [shearPosition_one, shearPosition_two]
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
    norm_num

end Shear

end Kontsevich

end
