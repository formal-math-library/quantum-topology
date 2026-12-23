/-
An iterated integral of two logarithmic derivatives over a triangle.
-/
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Kontsevich.Dilogarithm

/-!
# The triangle integral of `d log U ∧ d log (1 - U)`

Let `U` increase from `0` at `c` to `1` at `d`, with positive derivative `U'` in between.  Then
the integral of `(U' x / U x) * (U' y / (1 - U y))` over the triangle `c < y < x < d` is `π² / 6`:
the inner integral is `-log (1 - U x)`, and the substitution `u = U x` turns the outer one into
the dilogarithm integral of `-log (1 - u) / u` over the unit interval.

In the Kontsevich integral of the hump, the terms of degree two with crossing chords add up to
an integral of this shape.

## Main results

* `Kontsevich.integral_deriv_div_one_sub`: the inner integral.
* `Kontsevich.integral_deriv_div_mul_log`: the outer integral.
* `Kontsevich.integral_triangle_prod`: the integral over the triangle in `ℝ × ℝ`.
* `Kontsevich.integral_triangle_fin_two`: the same over the triangle in `Fin 2 → ℝ`.
-/

open MeasureTheory Set Real

namespace Kontsevich

section

variable {c d : ℝ} {U U' : ℝ → ℝ}

/-- A function that is continuous on a closed interval and has a positive derivative inside is
strictly increasing on it. -/
theorem strictMonoOn_of_hasDerivAt_pos (hcont : ContinuousOn U (Icc c d))
    (hderiv : ∀ x ∈ Ioo c d, HasDerivAt U (U' x) x) (hpos : ∀ x ∈ Ioo c d, 0 < U' x) :
    StrictMonoOn U (Icc c d) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc c d) hcont ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hderiv x hx).deriv]
  exact hpos x hx

/-- The inner integral: for `U` increasing from `0` at `c` to `1` at `d`, the function
`U' / (1 - U)` is integrable over `(c, x)` for `x < d`, with integral `-log (1 - U x)`. -/
theorem integral_deriv_div_one_sub (hcont : ContinuousOn U (Icc c d))
    (hderiv : ∀ x ∈ Ioo c d, HasDerivAt U (U' x) x) (hpos : ∀ x ∈ Ioo c d, 0 < U' x)
    (hc : U c = 0) (hd : U d = 1) {x : ℝ} (hx : x ∈ Ioo c d) :
    IntegrableOn (fun y => U' y / (1 - U y)) (Ioo c x) ∧
      ∫ y in Ioo c x, U' y / (1 - U y) = -Real.log (1 - U x) := by
  have hmono := strictMonoOn_of_hasDerivAt_pos hcont hderiv hpos
  have hcx : c ≤ x := hx.1.le
  have hsub : Icc c x ⊆ Icc c d := Icc_subset_Icc_right hx.2.le
  have hlt : ∀ y ∈ Icc c x, 0 < 1 - U y := by
    intro y hy
    have h1 : U y ≤ U x := hmono.monotoneOn (hsub hy) (hsub ⟨hcx, le_rfl⟩) hy.2
    have h2 : U x < U d := hmono (hsub ⟨hcx, le_rfl⟩) ⟨hx.1.le.trans hx.2.le, le_rfl⟩ hx.2
    rw [hd] at h2
    linarith
  have hGcont : ContinuousOn (fun y => -Real.log (1 - U y)) (Icc c x) := by
    refine ContinuousOn.neg (ContinuousOn.log ?_ ?_)
    · exact continuousOn_const.sub (hcont.mono hsub)
    · intro y hy
      exact (hlt y hy).ne'
  have hGderiv : ∀ y ∈ Ioo c x,
      HasDerivAt (fun y => -Real.log (1 - U y)) (U' y / (1 - U y)) y := by
    intro y hy
    have hy' : y ∈ Ioo c d := ⟨hy.1, hy.2.trans hx.2⟩
    have h1 : HasDerivAt (fun y => 1 - U y) (-U' y) y := by
      simpa using (hderiv y hy').const_sub 1
    have h2 : HasDerivAt (fun y => -Real.log (1 - U y)) (-(-U' y / (1 - U y))) y :=
      (h1.log (hlt y ⟨hy.1.le, hy.2.le⟩).ne').fun_neg
    rwa [neg_div, neg_neg] at h2
  have hGpos : ∀ y ∈ Ioo c x, 0 ≤ U' y / (1 - U y) := by
    intro y hy
    exact div_nonneg (hpos y ⟨hy.1, hy.2.trans hx.2⟩).le (hlt y ⟨hy.1.le, hy.2.le⟩).le
  have hint : IntegrableOn (fun y => U' y / (1 - U y)) (Ioc c x) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hGcont hGderiv hGpos
  refine ⟨hint.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcx hGcont hGderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).2 hint)]
  simp [hc]

/-- A function that is continuous on `[c, d]` with positive derivative inside maps the open
interval `(c, d)` onto the open interval between its end values. -/
theorem image_Ioo_of_hasDerivAt_pos (hcd : c < d) (hcont : ContinuousOn U (Icc c d))
    (hderiv : ∀ x ∈ Ioo c d, HasDerivAt U (U' x) x) (hpos : ∀ x ∈ Ioo c d, 0 < U' x) :
    U '' Ioo c d = Ioo (U c) (U d) := by
  have hmono := strictMonoOn_of_hasDerivAt_pos hcont hderiv hpos
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmono ⟨le_rfl, hcd.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
      hmono ⟨hx.1.le, hx.2.le⟩ ⟨hcd.le, le_rfl⟩ hx.2⟩
  · exact intermediate_value_Ioo hcd.le hcont

/-- The outer integral: for `U` increasing from `0` at `c` to `1` at `d`, the function
`(U' / U) * (-log (1 - U))` is integrable over `(c, d)`, with integral `π² / 6`. -/
theorem integral_deriv_div_mul_log (hcd : c < d) (hcont : ContinuousOn U (Icc c d))
    (hderiv : ∀ x ∈ Ioo c d, HasDerivAt U (U' x) x) (hpos : ∀ x ∈ Ioo c d, 0 < U' x)
    (hc : U c = 0) (hd : U d = 1) :
    IntegrableOn (fun x => U' x / U x * -Real.log (1 - U x)) (Ioo c d) ∧
      ∫ x in Ioo c d, U' x / U x * -Real.log (1 - U x) = π ^ 2 / 6 := by
  have hmono := strictMonoOn_of_hasDerivAt_pos hcont hderiv hpos
  have himage : U '' Ioo c d = Ioo 0 1 := by
    rw [image_Ioo_of_hasDerivAt_pos hcd hcont hderiv hpos, hc, hd]
  have hinj : InjOn U (Ioo c d) := (hmono.mono Ioo_subset_Icc_self).injOn
  have hd' : ∀ x ∈ Ioo c d, HasDerivWithinAt U (U' x) (Ioo c d) x :=
    fun x hx => (hderiv x hx).hasDerivWithinAt
  have heq : EqOn (fun x => |U' x| • (-(Real.log (1 - U x) / U x)))
      (fun x => U' x / U x * -Real.log (1 - U x)) (Ioo c d) := by
    intro x hx
    simp only [smul_eq_mul]
    rw [abs_of_pos (hpos x hx)]
    ring
  constructor
  · have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd' hinj
      (fun u => -(Real.log (1 - u) / u))).1
    rw [himage] at h1
    exact (h1 integrableOn_log_one_sub_div.neg).congr_fun heq measurableSet_Ioo
  · have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd' hinj
      (fun u => -(Real.log (1 - u) / u))
    rw [himage, integral_neg, integral_log_one_sub_div, neg_neg] at h2
    rw [h2]
    exact (setIntegral_congr_fun measurableSet_Ioo heq).symm

/-- The triangle integral in the plane: for `U` increasing from `0` at `c` to `1` at `d`, the
integral of `(U' x / U x) * (U' y / (1 - U y))` over `c < y < x < d` is `π² / 6`. -/
theorem integral_triangle_prod (hcd : c < d) (hUm : Measurable U) (hU'm : Measurable U')
    (hcont : ContinuousOn U (Icc c d))
    (hderiv : ∀ x ∈ Ioo c d, HasDerivAt U (U' x) x) (hpos : ∀ x ∈ Ioo c d, 0 < U' x)
    (hc : U c = 0) (hd : U d = 1) :
    ∫ p in {p : ℝ × ℝ | c < p.2 ∧ p.2 < p.1 ∧ p.1 < d},
      U' p.1 / U p.1 * (U' p.2 / (1 - U p.2)) = π ^ 2 / 6 := by
  set T : Set (ℝ × ℝ) := {p : ℝ × ℝ | c < p.2 ∧ p.2 < p.1 ∧ p.1 < d} with hT
  set F : ℝ × ℝ → ℝ := fun p => U' p.1 / U p.1 * (U' p.2 / (1 - U p.2)) with hF
  have hmono := strictMonoOn_of_hasDerivAt_pos hcont hderiv hpos
  have hTm : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  have hFm : Measurable F :=
    ((hU'm.comp measurable_fst).div (hUm.comp measurable_fst)).mul
      ((hU'm.comp measurable_snd).div (measurable_const.sub (hUm.comp measurable_snd)))
  have hslice : ∀ x y, T.indicator F (x, y) = (Ioo c d).indicator
      (fun x => (Ioo c x).indicator (fun y => U' x / U x * (U' y / (1 - U y))) y) x := by
    intro x y
    by_cases hx : x ∈ Ioo c d
    · by_cases hy : y ∈ Ioo c x
      · have : (x, y) ∈ T := ⟨hy.1, hy.2, hx.2⟩
        rw [indicator_of_mem this, indicator_of_mem hx, indicator_of_mem hy]
      · have : (x, y) ∉ T := fun h => hy ⟨h.1, h.2.1⟩
        rw [indicator_of_notMem this, indicator_of_mem hx, indicator_of_notMem hy]
    · have : (x, y) ∉ T := fun h => hx ⟨h.1.trans h.2.1, h.2.2⟩
      rw [indicator_of_notMem this, indicator_of_notMem hx]
  have hnonneg : ∀ p, 0 ≤ T.indicator F p := by
    intro p
    refine indicator_nonneg ?_ p
    intro p hp
    have hx : p.1 ∈ Ioo c d := ⟨hp.1.trans hp.2.1, hp.2.2⟩
    have hy : p.2 ∈ Ioo c d := ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have h1 : 0 < U p.1 := by
      have := hmono ⟨le_rfl, hcd.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
      rwa [hc] at this
    have h2 : U p.2 < 1 := by
      have := hmono ⟨hy.1.le, hy.2.le⟩ ⟨hcd.le, le_rfl⟩ hy.2
      rwa [hd] at this
    have h3 : 0 < 1 - U p.2 := by linarith
    exact mul_nonneg (div_nonneg (hpos _ hx).le h1.le) (div_nonneg (hpos _ hy).le h3.le)
  have hinner : ∀ x, ∫ y, T.indicator F (x, y) =
      (Ioo c d).indicator (fun x => U' x / U x * -Real.log (1 - U x)) x := by
    intro x
    simp only [hslice]
    by_cases hx : x ∈ Ioo c d
    · simp only [indicator_of_mem hx]
      rw [integral_indicator measurableSet_Ioo, integral_const_mul,
        (integral_deriv_div_one_sub hcont hderiv hpos hc hd hx).2]
    · simp only [indicator_of_notMem hx, integral_zero]
  have houter := integral_deriv_div_mul_log hcd hcont hderiv hpos hc hd
  have hint : Integrable (T.indicator F) (volume.prod volume) := by
    refine (integrable_prod_iff (hFm.indicator hTm).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      simp only [hslice]
      by_cases hx : x ∈ Ioo c d
      · simp only [indicator_of_mem hx]
        have h1 : IntegrableOn (fun y => U' x / U x * (U' y / (1 - U y))) (Ioo c x) :=
          (integral_deriv_div_one_sub hcont hderiv hpos hc hd hx).1.const_mul _
        exact h1.integrable_indicator measurableSet_Ioo
      · simp only [indicator_of_notMem hx]
        exact integrable_zero _ _ _
    · have : (fun x => ∫ y, ‖T.indicator F (x, y)‖) =
          (Ioo c d).indicator (fun x => U' x / U x * -Real.log (1 - U x)) := by
        funext x
        rw [← hinner x]
        congr 1
        funext y
        exact Real.norm_of_nonneg (hnonneg _)
      rw [this]
      exact houter.1.integrable_indicator measurableSet_Ioo
  rw [← integral_indicator hTm]
  change ∫ p, T.indicator F p ∂(volume.prod volume) = _
  rw [integral_prod _ hint]
  simp only [hinner]
  rw [integral_indicator measurableSet_Ioo]
  exact houter.2

/-- The triangle integral over `c < τ 1 < τ 0 < d` in `Fin 2 → ℝ`: for `U` increasing from `0`
at `c` to `1` at `d`, the integral of `(U' (τ 0) / U (τ 0)) * (U' (τ 1) / (1 - U (τ 1)))` is
`π² / 6`. -/
theorem integral_triangle_fin_two (hcd : c < d) (hUm : Measurable U) (hU'm : Measurable U')
    (hcont : ContinuousOn U (Icc c d))
    (hderiv : ∀ x ∈ Ioo c d, HasDerivAt U (U' x) x) (hpos : ∀ x ∈ Ioo c d, 0 < U' x)
    (hc : U c = 0) (hd : U d = 1) :
    ∫ τ in {τ : Fin 2 → ℝ | c < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < d},
      U' (τ 0) / U (τ 0) * (U' (τ 1) / (1 - U (τ 1))) = π ^ 2 / 6 := by
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun p : ℝ × ℝ => U' p.1 / U p.1 * (U' p.2 / (1 - U p.2)))
    {p : ℝ × ℝ | c < p.2 ∧ p.2 < p.1 ∧ p.1 < d}
  rw [integral_triangle_prod hcd hUm hU'm hcont hderiv hpos hc hd] at h
  exact h

end

end Kontsevich
