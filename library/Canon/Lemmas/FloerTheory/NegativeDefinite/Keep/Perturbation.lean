/-
The height near the exceptional sphere of a blown-up saddle, perturbed along the sphere.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The perturbed saddle on the blown-up plane

The saddle `-‖z₁‖² + ‖z₂‖²` of `ℂ × ℂ` is read on the blow-up in the chart `(l, u) ↦ (l, l u)`;
there it is `h ‖z‖²` with `h = (‖u‖² - 1) / (‖u‖² + 1)`.  Replacing `‖z‖²` by a positive
increasing `ρ ‖z‖²`, equal to it from `1/2` on, leaves the zero set `h = 0` outside and makes the
two lines of the axes the only critical points, of index two, one below and one above zero.

## Main results

* `FloerTheory.NegativeDefinite.Perturbation.exists_small`: small perturbations increase.
* `FloerTheory.NegativeDefinite.Perturbation.height_swap`: the other chart.
* `FloerTheory.NegativeDefinite.Perturbation.eq_zero_of_fderiv_eq_zero`: the critical point.
* `FloerTheory.NegativeDefinite.Perturbation.exists_morseCoordinates`: its standard coordinates.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.Perturbation

/-- The perturbed square of the norm: raised by `τ` up to `1/4`, unchanged from `1/2` on. -/
def raised (τ t : ℝ) : ℝ := t + τ * (1 - Real.smoothTransition (4 * t - 1))

/-- The perturbed square of the norm is smooth. -/
theorem contDiff_raised (τ : ℝ) : ContDiff ℝ ∞ (raised τ) :=
  contDiff_id.add (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))

/-- From `1/2` on nothing is changed. -/
theorem raised_of_ge {τ t : ℝ} (ht : 1 / 2 ≤ t) : raised τ t = t := by
  rw [raised, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, add_zero]

/-- Up to `1/4` the square is raised by `τ`. -/
theorem raised_of_le {τ t : ℝ} (ht : t ≤ 1 / 4) : raised τ t = t + τ := by
  rw [raised, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- The perturbed square is positive. -/
theorem raised_pos {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) : 0 < raised τ t := by
  rcases le_total t (1 / 4) with h | h
  · rw [raised_of_le h]; linarith
  · have := Real.smoothTransition.le_one (4 * t - 1)
    have : 0 ≤ τ * (1 - Real.smoothTransition (4 * t - 1)) := mul_nonneg hτ.le (by linarith)
    rw [raised]
    linarith

/-- The perturbation is at most `τ`. -/
theorem raised_le {τ t : ℝ} (hτ : 0 ≤ τ) : raised τ t ≤ t + τ := by
  have := Real.smoothTransition.nonneg (4 * t - 1)
  have := mul_nonneg hτ this
  rw [raised]
  linarith

/-- **Small perturbations increase.** -/
theorem exists_small : ∃ τ₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∀ t, 0 < deriv (raised τ) t := by
  set g : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 1) with hg
  have hgs : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hgs.continuous_deriv (WithTop.coe_le_coe.2 le_top)).continuousOn
  refine ⟨(|B| + 1)⁻¹, by positivity, fun τ hτ hτB t => ?_⟩
  have hd : HasDerivAt (raised τ) (1 + τ * -deriv g t) t :=
    (hasDerivAt_id t).add (((hgs.differentiable (by simp) t).hasDerivAt.const_sub 1).const_mul τ)
  rw [hd.deriv]
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · have h1 : |deriv g t| ≤ |B| + 1 := ((hB t h).trans (le_abs_self B)).trans (by linarith)
    have h2 : τ * |deriv g t| < 1 :=
      (mul_le_mul_of_nonneg_left h1 hτ.le).trans_lt (by
        have := mul_lt_mul_of_pos_right hτB (by positivity : (0 : ℝ) < |B| + 1)
        rwa [inv_mul_cancel₀ (by positivity)] at this)
    nlinarith [le_abs_self (deriv g t), hτ]
  · have h0 : deriv g t = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · refine (EventuallyEq.deriv_eq (f₁ := g) (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [eventually_lt_nhds h] with s hs
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      · refine (EventuallyEq.deriv_eq (f₁ := g) (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
        filter_upwards [eventually_gt_nhds h] with s hs
        exact Real.smoothTransition.one_of_one_le (by linarith)
    rw [h0]
    linarith

/-- The square of the norm of the image point. -/
def squared (x : ℂ × ℂ) : ℝ := ‖x.1‖ ^ 2 * (1 + ‖x.2‖ ^ 2)

/-- The saddle on the unit sphere at the line of a point of the chart. -/
def sphereHeight (u : ℂ) : ℝ := (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)

/-- The perturbed saddle in the chart. -/
def height (τ : ℝ) (x : ℂ × ℂ) : ℝ := sphereHeight x.2 * raised τ (squared x)

/-- The height is smooth. -/
theorem contDiff_height (τ : ℝ) : ContDiff ℝ ∞ (height τ) := by
  have h1 : ContDiff ℝ ∞ fun x : ℂ × ℂ => ‖x.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun x : ℂ × ℂ => ‖x.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  exact ((h2.sub contDiff_const).div (h2.add contDiff_const) fun x => by positivity).mul
    ((contDiff_raised τ).comp (h1.mul (contDiff_const.add h2)))

/-- Far from the exceptional sphere the height is the saddle at the image point. -/
theorem height_of_ge {τ : ℝ} {x : ℂ × ℂ} (hx : 1 / 2 ≤ squared x) :
    height τ x = -‖x.1‖ ^ 2 + ‖x.1 * x.2‖ ^ 2 := by
  rw [height, raised_of_ge hx, sphereHeight, squared, norm_mul]
  field_simp
  ring

/-- In the other chart the height is the negative. -/
theorem height_swap (τ : ℝ) {x : ℂ × ℂ} (hx : x.2 ≠ 0) :
    height τ (x.1 * x.2, x.2⁻¹) = -height τ x := by
  have h2 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hs : squared (x.1 * x.2, x.2⁻¹) = squared x := by
    simp only [squared, norm_mul, norm_inv]
    field_simp
    ring
  rw [height, height, hs, ← neg_mul]
  congr 1
  simp only [sphereHeight, norm_inv]
  field_simp
  ring

/-- The height vanishes exactly over the equator of the sphere. -/
theorem height_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) {x : ℂ × ℂ} : height τ x = 0 ↔ ‖x.2‖ = 1 := by
  have hp : 0 < raised τ (squared x) := raised_pos hτ (by rw [squared]; positivity)
  have hden : ‖x.2‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [height, mul_eq_zero, or_iff_left hp.ne', sphereHeight, div_eq_zero_iff, or_iff_left hden,
    sub_eq_zero, sq_eq_one_iff]
  exact ⟨fun h => h.resolve_right fun h' => by linarith [norm_nonneg x.2], Or.inl⟩

/-- The height is bounded by the perturbed square. -/
theorem abs_height_le {τ : ℝ} (hτ : 0 < τ) (x : ℂ × ℂ) : |height τ x| ≤ squared x + τ := by
  have hp : 0 < raised τ (squared x) := raised_pos hτ (by rw [squared]; positivity)
  have h1 : |sphereHeight x.2| ≤ 1 := by
    rw [sphereHeight, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖x.2‖ ^ 2 + 1),
      div_le_one (by positivity), abs_le]
    constructor <;> nlinarith [sq_nonneg ‖x.2‖]
  rw [height, abs_mul, abs_of_pos hp]
  exact (mul_le_of_le_one_left hp.le h1).trans (raised_le hτ.le)

/-- Along the line through the origin of the fibre the saddle of the sphere increases. -/
theorem hasDerivAt_sphereHeight_smul (u : ℂ) :
    HasDerivAt (fun s : ℝ => sphereHeight ((1 + s) • u))
      (4 * ‖u‖ ^ 2 / (‖u‖ ^ 2 + 1) ^ 2) 0 := by
  have e : (fun s : ℝ => sphereHeight ((1 + s) • u)) =
      fun s : ℝ => ((1 + s) ^ 2 * ‖u‖ ^ 2 - 1) / ((1 + s) ^ 2 * ‖u‖ ^ 2 + 1) := by
    funext s
    rw [sphereHeight, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e]
  have h : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 * ‖u‖ ^ 2) (2 * ‖u‖ ^ 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).mul_const (‖u‖ ^ 2)
  refine ((h.sub_const 1).fun_div (h.add_const 1) (by positivity)).congr_deriv ?_
  simp only [add_zero, one_pow, one_mul]
  ring

/-- **The only critical point of the chart is its origin.** -/
theorem eq_zero_of_fderiv_eq_zero {τ : ℝ} (hτ : 0 < τ) (hd : ∀ t, 0 < deriv (raised τ) t)
    {x : ℂ × ℂ} (hx : fderiv ℝ (height τ) x = 0) : x = 0 := by
  have hF : HasFDerivAt (height τ) (0 : ℂ × ℂ →L[ℝ] ℝ) x :=
    hx ▸ ((contDiff_height τ).differentiable (by simp) x).hasFDerivAt
  have hp : 0 < raised τ (squared x) := raised_pos hτ (by rw [squared]; positivity)
  have hr : HasDerivAt (raised τ) (deriv (raised τ) (squared x)) (squared x) :=
    (((contDiff_raised τ).differentiable (by simp)) _).hasDerivAt
  -- along the fibre
  have h1 : sphereHeight x.2 * (deriv (raised τ) (squared x) * (2 * squared x)) = 0 := by
    have hc : HasDerivAt (fun s : ℝ => ((1 + s) • x.1, x.2)) (x.1, 0) 0 :=
      HasDerivAt.prodMk (by simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x.1))
        (hasDerivAt_const _ _)
    have hz : HasDerivAt (fun s : ℝ => height τ ((1 + s) • x.1, x.2)) 0 0 := by
      simpa [comp_def] using hF.comp_hasDerivAt_of_eq 0 hc (by simp)
    have hs : HasDerivAt (fun s : ℝ => squared ((1 + s) • x.1, x.2)) (2 * squared x) 0 := by
      have e : (fun s : ℝ => squared ((1 + s) • x.1, x.2)) =
          fun s : ℝ => (1 + s) ^ 2 * squared x := by
        funext s
        rw [squared, squared, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
      rw [e]
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).mul_const (squared x)
    exact ((hr.comp_of_eq 0 hs (by simp)).const_mul (sphereHeight x.2)).unique hz
  -- along the sphere
  have h2 : sphereHeight x.2 = 0 ∨ x.1 = 0 → x.2 = 0 := fun hor => by
    by_contra hu
    have hc : HasDerivAt (fun s : ℝ => (x.1, (1 + s) • x.2)) (0, x.2) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const _ _)
        (by simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x.2))
    have hz : HasDerivAt (fun s : ℝ => height τ (x.1, (1 + s) • x.2)) 0 0 := by
      simpa [comp_def] using hF.comp_hasDerivAt_of_eq 0 hc (by simp)
    have hs : ∃ d, HasDerivAt (fun s : ℝ => squared (x.1, (1 + s) • x.2)) d 0 ∧
        (x.1 = 0 → d = 0) := by
      have e : (fun s : ℝ => squared (x.1, (1 + s) • x.2)) =
          fun s : ℝ => ‖x.1‖ ^ 2 * (1 + (1 + s) ^ 2 * ‖x.2‖ ^ 2) := by
        funext s
        rw [squared, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      refine ⟨‖x.1‖ ^ 2 * (2 * ‖x.2‖ ^ 2), ?_, fun h => by simp [h]⟩
      rw [e]
      simpa using (((((hasDerivAt_id (0 : ℝ)).const_add 1).fun_pow 2).mul_const
        (‖x.2‖ ^ 2)).const_add 1).const_mul (‖x.1‖ ^ 2)
    obtain ⟨d, hsd, hd0⟩ := hs
    have hu' := ((hasDerivAt_sphereHeight_smul x.2).fun_mul (hr.comp_of_eq 0 hsd (by simp))).unique hz
    simp only [add_zero, one_smul, comp_apply] at hu'
    have hpos : 0 < 4 * ‖x.2‖ ^ 2 / (‖x.2‖ ^ 2 + 1) ^ 2 * raised τ (squared x) := by
      have : 0 < ‖x.2‖ := norm_pos_iff.2 hu
      positivity
    rcases hor with h | h
    · rw [h, zero_mul, add_zero] at hu'
      exact hpos.ne' hu'
    · rw [hd0 h, mul_zero, mul_zero, add_zero] at hu'
      exact hpos.ne' hu'
  rcases mul_eq_zero.1 h1 with h | h
  · have hu := h2 (Or.inl h)
    rw [sphereHeight, hu] at h
    norm_num at h
  · have hsq : squared x = 0 := by simpa [(hd _).ne'] using h
    have hl : x.1 = 0 := by
      rw [squared, mul_eq_zero] at hsq
      rcases hsq with h | h
      · simpa using h
      · nlinarith [sq_nonneg ‖x.2‖]
    exact Prod.ext hl (h2 (Or.inr hl))

/-- The standard coordinates at the origin. -/
def coordsFun (τ : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (Real.sqrt (1 - ‖x.2‖ ^ 2) • x.1, Real.sqrt (2 * τ / (1 + ‖x.2‖ ^ 2)) • x.2)

/-- The inverse of the standard coordinates. -/
def coordsInv (τ : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  ((Real.sqrt (1 - ‖y.2‖ ^ 2 / (2 * τ - ‖y.2‖ ^ 2)))⁻¹ • y.1,
    (Real.sqrt (2 * τ - ‖y.2‖ ^ 2))⁻¹ • y.2)

/-- **Standard coordinates at the critical point.** -/
theorem exists_morseCoordinates {τ : ℝ} (hτ : 0 < τ) :
    ∃ φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), (0 : ℂ × ℂ) ∈ φ.source ∧ φ 0 = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ x ∈ φ.source, height τ x = -τ + (-‖(φ x).1‖ ^ 2 + ‖(φ x).2‖ ^ 2) := by
  set S : Set (ℂ × ℂ) := {x | ‖x.2‖ < 1 ∧ squared x < 1 / 4}
  set S' : Set (ℂ × ℂ) := {y | ‖y.2‖ ^ 2 < τ}
  have hS : IsOpen S := (isOpen_lt (show Continuous fun x : ℂ × ℂ => ‖x.2‖ by fun_prop) continuous_const).inter
    (isOpen_lt (show Continuous fun x : ℂ × ℂ => ‖x.1‖ ^ 2 * (1 + ‖x.2‖ ^ 2) by fun_prop)
      continuous_const)
  have hS' : IsOpen S' := isOpen_lt (show Continuous fun y : ℂ × ℂ => ‖y.2‖ ^ 2 by fun_prop)
    continuous_const
  have hn2 : ContDiff ℝ ∞ fun x : ℂ × ℂ => ‖x.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  have hlt : ∀ {x : ℂ × ℂ}, x ∈ S → ‖x.2‖ ^ 2 < 1 := fun {x} hx => by
    nlinarith [hx.1, norm_nonneg x.2]
  have hn : ∀ x : ℂ × ℂ, ‖(coordsFun τ x).2‖ ^ 2 = 2 * τ / (1 + ‖x.2‖ ^ 2) * ‖x.2‖ ^ 2 := fun x => by
    rw [coordsFun, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have hto : ∀ {x}, x ∈ S → coordsFun τ x ∈ S' := fun {x} hx => by
    show _ < τ
    rw [hn, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [hlt hx]
  have hinv : ∀ {x}, x ∈ S → coordsInv τ (coordsFun τ x) = x := fun {x} hx => by
    have hpos : (0 : ℝ) < 1 + ‖x.2‖ ^ 2 := by positivity
    have e1 : 2 * τ - ‖(coordsFun τ x).2‖ ^ 2 = 2 * τ / (1 + ‖x.2‖ ^ 2) := by
      rw [hn]; field_simp; ring
    have e2 : ‖(coordsFun τ x).2‖ ^ 2 / (2 * τ - ‖(coordsFun τ x).2‖ ^ 2) = ‖x.2‖ ^ 2 := by
      rw [e1, hn]; field_simp
    rw [coordsInv, e2, e1]
    refine Prod.ext ?_ ?_ <;> simp only [coordsFun, smul_smul]
    · rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by linarith [hlt hx])), one_smul]
    · rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by positivity)), one_smul]
  have hn' : ∀ {y}, y ∈ S' → ‖(coordsInv τ y).2‖ ^ 2 = ‖y.2‖ ^ 2 / (2 * τ - ‖y.2‖ ^ 2) :=
    fun {y} hy => by
      have : 0 < 2 * τ - ‖y.2‖ ^ 2 := by linarith [show ‖y.2‖ ^ 2 < τ from hy]
      rw [coordsInv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt this.le]
      ring
  have hinv' : ∀ {y}, y ∈ S' → coordsFun τ (coordsInv τ y) = y := fun {y} hy => by
    have hy' : ‖y.2‖ ^ 2 < τ := hy
    have hd : 0 < 2 * τ - ‖y.2‖ ^ 2 := by linarith
    have hq : ‖y.2‖ ^ 2 / (2 * τ - ‖y.2‖ ^ 2) < 1 := by rw [div_lt_one hd]; linarith
    have e1 : 2 * τ / (1 + ‖(coordsInv τ y).2‖ ^ 2) = 2 * τ - ‖y.2‖ ^ 2 := by
      rw [hn' hy]; field_simp; ring
    rw [coordsFun, e1, hn' hy]
    refine Prod.ext ?_ ?_ <;> simp only [coordsInv, smul_smul]
    · rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by linarith)), one_smul]
    · rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hd), one_smul]
  have hc : ContDiffOn ℝ ∞ (coordsFun τ) S := fun x hx => ((((contDiff_const.sub hn2).contDiffAt
      |>.sqrt (by linarith [hlt hx])).smul contDiffAt_fst).prodMk
    ((((contDiff_const.div (contDiff_const.add hn2) fun x => by positivity).contDiffAt).sqrt
      (show (2 * τ / (1 + ‖x.2‖ ^ 2)) ≠ 0 by positivity)).smul contDiffAt_snd)).contDiffWithinAt
  have hc' : ContDiffOn ℝ ∞ (coordsInv τ) S' := fun y hy => by
    have hy' : ‖y.2‖ ^ 2 < τ := hy
    have hd : 0 < 2 * τ - ‖y.2‖ ^ 2 := by linarith
    have hq : ‖y.2‖ ^ 2 / (2 * τ - ‖y.2‖ ^ 2) < 1 := by rw [div_lt_one hd]; linarith
    exact (((((contDiffAt_const.sub (hn2.contDiffAt.div (contDiffAt_const.sub hn2.contDiffAt)
        hd.ne')).sqrt (show 1 - ‖y.2‖ ^ 2 / (2 * τ - ‖y.2‖ ^ 2) ≠ 0 by linarith)).inv
      (show Real.sqrt (1 - ‖y.2‖ ^ 2 / (2 * τ - ‖y.2‖ ^ 2)) ≠ 0 from
        Real.sqrt_ne_zero'.2 (by linarith))).smul
      contDiffAt_fst).prodMk (((((contDiffAt_const.sub hn2.contDiffAt).sqrt hd.ne').inv
      (Real.sqrt_ne_zero'.2 hd))).smul contDiffAt_snd)).contDiffWithinAt
  -- the coordinates
  set T : Set (ℂ × ℂ) := S' ∩ coordsInv τ ⁻¹' S
  have hT : IsOpen T := hc'.continuousOn.isOpen_inter_preimage hS' hS
  let φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := coordsFun τ
      invFun := coordsInv τ
      source := S
      target := T
      map_source' := fun x hx => ⟨hto hx, show coordsInv τ (coordsFun τ x) ∈ S by rwa [hinv hx]⟩
      map_target' := fun y hy => hy.2
      left_inv' := fun x hx => hinv hx
      right_inv' := fun y hy => hinv' hy.1
      open_source := hS
      open_target := hT
      continuousOn_toFun := hc.continuousOn
      continuousOn_invFun := hc'.continuousOn.mono inter_subset_left }
  refine ⟨φ, ⟨by simp, by simp [squared]⟩, by simp [φ, coordsFun], hc, hc'.mono inter_subset_left,
    fun x hx => ?_⟩
  show height τ x = -τ + (-‖(coordsFun τ x).1‖ ^ 2 + ‖(coordsFun τ x).2‖ ^ 2)
  rw [hn, height, raised_of_le hx.2.le, sphereHeight, squared, coordsFun, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith [hlt hx])]
  field_simp
  ring

end FloerTheory.NegativeDefinite.Perturbation

end
