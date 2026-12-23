/-
Heights over moving shadows of bands.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Heights over moving shadows

A band over a shadow in a surface is lifted by a height which depends on the position along the
band only.  For a closed band the height rises everywhere outside a short interval about the base
point, in which it falls back; for a band with two ends it rises outside short ramps at the ends,
where it vanishes.  Where the height is not stationary the lift is immersed as soon as the cross
field of the shadow has no zero.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_loopHeight`: the height along a closed band.
* `FurtherTheory.ColouredRelUnique.exists_ramp`: the ramps at two ends.
* `FurtherTheory.ColouredRelUnique.injective_mfderivWithin_lift`: the lift is immersed.
* `FurtherTheory.ColouredRelUnique.exists_pos_forall_mem`: uniform thresholds on compact sets.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- A periodic height bounded by one which increases strictly, with positive velocity, outside
the interval of radius `e` about the integers. -/
theorem exists_loopHeight {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 8) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s, g (s + 1) = g s) ∧ (∀ s, |g s| ≤ 1) ∧
      (∀ s ∈ Icc e (1 - e), 0 < deriv g s) ∧ StrictMonoOn g (Icc e (1 - e)) := by
  set c := Real.cos (2 * π * e) with hc
  have hπ := Real.pi_pos
  have hc1 : c < 1 := by
    rw [hc, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  set q : ℝ := 2 / (1 + c) with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ (by linarith)]; linarith
  have hqc : q * c < 1 := by rw [hq, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hden : ∀ s : ℝ, 0 < q - Real.cos (2 * π * s) := fun s => by
    linarith [Real.cos_le_one (2 * π * s)]
  set r := √(q ^ 2 - 1) with hr
  have hrp : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  let g : ℝ → ℝ := fun s => -r * Real.sin (2 * π * s) / (q - Real.cos (2 * π * s))
  have hgs : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).div
      (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
      fun s => (hden s).ne'
  have hd : ∀ s, HasDerivAt g (2 * π * r * (1 - q * Real.cos (2 * π * s)) /
      (q - Real.cos (2 * π * s)) ^ 2) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * π)
    refine ((hl.sin.const_mul (-r)).div (hl.cos.const_sub q) (hden s).ne').congr_deriv ?_
    congr 1
    linear_combination (2 * π * r) * Real.sin_sq_add_cos_sq (2 * π * s)
  have hcos : ∀ s ∈ Icc e (1 - e), Real.cos (2 * π * s) ≤ c := by
    rintro s ⟨h1, h2⟩
    rcases le_total s (1 / 2) with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  have hpos : ∀ s ∈ Icc e (1 - e), 0 < deriv g s := by
    intro s hs
    rw [(hd s).deriv]
    refine div_pos (mul_pos (by positivity) ?_) (pow_pos (hden s) 2)
    nlinarith [hcos s hs]
  refine ⟨g, hgs, fun s => ?_, fun s => ?_, hpos, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hgs.continuous.continuousOn fun s hs => hpos s (interior_subset hs)⟩
  · simp only [g, mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · rw [abs_div, abs_of_pos (hden s), div_le_one (hden s)]
    refine abs_le_of_sq_le_sq ?_ (hden s).le
    have hsq : r ^ 2 = q ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith [sq_nonneg (q * Real.cos (2 * π * s) - 1),
      Real.sin_sq_add_cos_sq (2 * π * s), hsq]

/-- A cut-off which vanishes near both ends of `[0, 1]` and is one outside two short ramps. -/
theorem exists_ramp {e : ℝ} (he : 0 < e) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, s ≤ e / 2 ∨ 1 - e / 2 ≤ s → φ s = 0) ∧
      (∀ s, φ s ∈ Icc (0 : ℝ) 1) ∧ ∀ s ∈ Icc e (1 - e), φ s = 1 := by
  refine ⟨fun s => smoothTransition (2 * s / e - 1) * smoothTransition (2 * (1 - s) / e - 1), ?_,
    fun s hs => ?_, fun s => ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩, fun s hs => ?_⟩
  · exact (smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const e).sub
      contDiff_const)).mul (smoothTransition.contDiff.comp
        (((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const e).sub contDiff_const))
  · simp only
    rcases hs with hs | hs
    · rw [smoothTransition.zero_of_nonpos (x := 2 * s / e - 1)
        (by rw [sub_nonpos, div_le_one he]; linarith), zero_mul]
    · rw [smoothTransition.zero_of_nonpos (x := 2 * (1 - s) / e - 1)
        (by rw [sub_nonpos, div_le_one he]; linarith), mul_zero]
  · simp only
    rw [smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ he]; linarith [hs.1]),
      smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ he]; linarith [hs.2]),
      one_mul]

/-- On a compact set an open set containing the zeros of a nonnegative function contains the
points where the function is small. -/
theorem exists_pos_forall_mem {X : Type*} [TopologicalSpace X] {C O : Set X} (hC : IsCompact C)
    (hO : IsOpen O) {g : X → ℝ} (hg : ContinuousOn g C) (hg0 : ∀ x ∈ C, 0 ≤ g x)
    (h : ∀ x ∈ C, g x = 0 → x ∈ O) :
    ∃ η > 0, ∀ x ∈ C, g x ≤ η → x ∈ O := by
  rcases (C \ O).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun x hx _ => of_not_not fun hxO => (h0.symm ▸ ⟨hx, hxO⟩ : x ∈ (∅ : Set X))⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := (hC.diff hO).exists_isMinOn h0 (hg.mono sdiff_subset)
    have hp : 0 < g x₀ := (hg0 x₀ hx₀.1).lt_of_ne fun he => hx₀.2 (h x₀ hx₀.1 he.symm)
    refine ⟨g x₀ / 2, half_pos hp, fun x hx hxη => ?_⟩
    by_contra hxO
    have : g x₀ ≤ g x := hmin (show x ∈ C \ O from ⟨hx, hxO⟩)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- **The lift of a shadow is immersed** where the shadow is, and where the height moves and the
cross field of the shadow is not zero. -/
theorem injective_mfderivWithin_lift {f : ℝ × ℝ → F} {z : ℝ → ℝ} {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hS : UniqueDiffWithinAt ℝ S p) (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J f S p)
    (hz : DifferentiableAt ℝ z p.1)
    (h : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f S p) ∨
      deriv z p.1 ≠ 0 ∧ mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f S p ((0, 1) : ℝ × ℝ) ≠ 0) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (J.prod 𝓘(ℝ, ℝ)) (fun q => (f q, z q.1)) S p) := by
  have hzf : HasFDerivAt (fun q : ℝ × ℝ => z q.1)
      (deriv z p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine ((hz.hasDerivAt.hasFDerivAt).comp p hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp [mul_comm]
  rw [mfderivWithin_prodMk hf hzf.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      hS.uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin,
    hzf.hasFDerivWithinAt.fderivWithin hS]
  let A : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J f S p
  show Function.Injective (A.prod (deriv z p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, Prod.mk_eq_zero] at hxy
  rcases h with h | ⟨hz', hy⟩
  · have hA : Function.Injective A := h
    exact hA (hxy.1.trans (map_zero A).symm)
  · obtain rfl : x = 0 := (mul_eq_zero.1 hxy.2).resolve_left hz'
    have hA : y • A ((0, 1) : ℝ × ℝ) = 0 := by
      rw [← map_smul]
      simpa using hxy.1
    rcases smul_eq_zero.1 hA with h0 | h0
    · rw [h0]; rfl
    · exact absurd h0 hy

end FurtherTheory.ColouredRelUnique
