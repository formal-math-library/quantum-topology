/-
A family of loops from a Legendrian flying saucer to a round meridian.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Meridians around a thin bundle

In page coordinates `(t, w)` the bundle is the short arc of `‖w‖ = 1/√3` about the positive
real axis.  With `w = exp Z / √3` and `3 - 3 exp (-2 Re Z) = y` the contact condition is
`d(Im Z) = y dt`.  For `0 ≤ u` the loops `θ ↦ (meridianAngle, meridianPage)` go from a flying
saucer around the bundle (`u = 0`) to the circle `ρ e^{-iθ}` of one page (`u = 1`).  They are
embedded, immersed and miss the bundle.

## Main results

* `Lasagna.EndLinkModel.meridian_ne_bundle`: the loops miss the bundle.
* `Lasagna.EndLinkModel.meridian_injective`, `Lasagna.EndLinkModel.meridian_immersed`.
* `Lasagna.EndLinkModel.meridian_contact`: the first loop is Legendrian.
-/

open scoped ContDiff Real
open Real (smoothTransition)
open Complex (I)

noncomputable section

namespace Lasagna.EndLinkModel

/-- The radius `1/√3` of the strands. -/
def strandRadius : ℝ := (√3)⁻¹

/-- The radius of the strands is positive and below one. -/
theorem strandRadius_pos : 0 < strandRadius ∧ strandRadius < 3 / 5 := by
  have h : (5 / 3 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 (by norm_num)), ?_⟩
  rw [strandRadius, inv_lt_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
  norm_num
  linarith

/-- The square of the radius of the strands. -/
theorem strandRadius_sq : strandRadius ^ 2 = 1 / 3 := by
  rw [strandRadius, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The first stage: the saucer becomes flat in the angle. -/
def flatStage (u : ℝ) : ℝ := smoothTransition (4 * u)

/-- The second stage: the loop becomes a circle in the logarithmic coordinate. -/
def roundStage (u : ℝ) : ℝ := smoothTransition (4 * u - 1)

/-- The third stage: the exponential becomes affine. -/
def linearStage (u : ℝ) : ℝ := smoothTransition (4 * u - 2)

/-- The fourth stage: the circle grows and moves to the centre. -/
def growStage (u : ℝ) : ℝ := smoothTransition (4 * u - 3)

/-- The four stages follow each other. -/
theorem stages_cases (u : ℝ) :
    (flatStage u < 1 ∧ roundStage u = 0 ∧ linearStage u = 0 ∧ growStage u = 0) ∨
      (flatStage u = 1 ∧ growStage u = 0) ∨
      (flatStage u = 1 ∧ roundStage u = 1 ∧ linearStage u = 1) := by
  rcases lt_or_ge (4 * u) 1 with h | h
  · exact Or.inl ⟨Real.smoothTransition.lt_one_of_lt_one h, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith)⟩
  rcases le_or_gt (4 * u) 3 with h' | h'
  · exact Or.inr (Or.inl ⟨smoothTransition.one_of_one_le h,
      smoothTransition.zero_of_nonpos (by linarith)⟩)
  · exact Or.inr (Or.inr ⟨smoothTransition.one_of_one_le h,
      smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)⟩)

/-- The angle of the loop about the page `t₀`. -/
def meridianAngle (ℓ t₀ u θ : ℝ) : ℝ := t₀ + (1 - flatStage u) * ℓ * Real.cos θ

/-- The slope coordinate. -/
def meridianSlope (ℓ u θ : ℝ) : ℝ :=
  Real.cos θ * ((1 - flatStage u) * (3 / 50) * Real.sin θ + flatStage u * (ℓ / 50))

/-- The real part of the logarithmic coordinate at a slope. -/
def slopeLog (y : ℝ) : ℝ := -(Real.log (1 - y / 3)) / 2

/-- The logarithmic coordinate of the loop. -/
def meridianLog (ℓ u θ : ℝ) : ℂ :=
  ⟨(1 - roundStage u) * slopeLog (meridianSlope ℓ u θ) + roundStage u * (ℓ / 300) * Real.cos θ,
    (1 - roundStage u) *
        (ℓ / 100 - ℓ / 50 * ((1 - flatStage u) * Real.sin θ ^ 3 + flatStage u * Real.sin θ)) -
      roundStage u * (ℓ / 300) * Real.sin θ⟩

/-- The page coordinate of the loop. -/
def meridianPage (ℓ ρ u θ : ℝ) : ℂ :=
  (1 - (growStage u : ℂ)) * strandRadius *
      ((1 - (linearStage u : ℂ)) * Complex.exp (meridianLog ℓ u θ) +
        (linearStage u : ℂ) * (1 + meridianLog ℓ u θ)) +
    (growStage u : ℂ) * ρ * ⟨Real.cos θ, -Real.sin θ⟩

/-! ### Bounds -/

/-- The logarithm at a small slope has the sign of the slope and is of its order. -/
theorem slopeLog_mul_ge {y : ℝ} (hy : |y| ≤ 1 / 10) : y ^ 2 / 8 ≤ slopeLog y * y := by
  have h := abs_le.1 hy
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - y / 3 by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - y / 3 by linarith)
  have h3 : 1 - (1 - y / 3)⁻¹ = -(y / 3) / (1 - y / 3) := by
    rw [eq_div_iff (by linarith), sub_mul, inv_mul_cancel₀ (by linarith)]
    ring
  rw [h3, div_le_iff₀ (show (0 : ℝ) < 1 - y / 3 by linarith)] at h2
  unfold slopeLog
  rcases le_total 0 y with hy0 | hy0
  · nlinarith
  · have h4 : Real.log (1 - y / 3) * (1 - y / 3) * -y ≥ -(y / 3) * -y := by nlinarith
    have h5 : 0 ≤ Real.log (1 - y / 3) := Real.log_nonneg (by linarith)
    nlinarith [mul_nonneg h5 (neg_nonneg.2 hy0)]

/-- The logarithm at a small slope is small. -/
theorem abs_slopeLog_le {y : ℝ} (hy : |y| ≤ 1 / 10) : |slopeLog y| ≤ |y| / 5 := by
  have h := abs_le.1 hy
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - y / 3 by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - y / 3 by linarith)
  have h3 : 1 - (1 - y / 3)⁻¹ = -(y / 3) / (1 - y / 3) := by
    rw [eq_div_iff (by linarith), sub_mul, inv_mul_cancel₀ (by linarith)]
    ring
  rw [h3, div_le_iff₀ (show (0 : ℝ) < 1 - y / 3 by linarith)] at h2
  unfold slopeLog
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_le]
    constructor <;> nlinarith
  · rw [abs_of_nonpos hy0, abs_le]
    constructor <;> nlinarith

/-- The logarithm grows with the slope. -/
theorem slopeLog_strictMonoOn : StrictMonoOn slopeLog (Set.Iio 3) := by
  intro a _ b (hb : b < 3) hab
  have := Real.log_lt_log (show (0 : ℝ) < 1 - b / 3 by linarith)
    (show 1 - b / 3 < 1 - a / 3 by linarith)
  simp only [slopeLog]
  linarith

variable {ℓ : ℝ}

/-- The slope is small. -/
theorem abs_meridianSlope_le (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (u θ : ℝ) :
    |meridianSlope ℓ u θ| ≤ 3 / 50 := by
  have h0 : 0 ≤ flatStage u := smoothTransition.nonneg _
  have h1 : 0 ≤ 1 - flatStage u := sub_nonneg.2 (smoothTransition.le_one _)
  rw [meridianSlope, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans ?_
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one θ) h1,
      mul_le_mul_of_nonneg_left (Real.neg_one_le_sin θ) h1,
      mul_le_mul_of_nonneg_left hℓ' h0, mul_nonneg h0 hℓ]

/-- The logarithmic coordinate is small. -/
theorem norm_meridianLog_le (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (u θ : ℝ) :
    ‖meridianLog ℓ u θ‖ ≤ 1 / 10 := by
  have g0 : 0 ≤ roundStage u := smoothTransition.nonneg _
  have g1 : 0 ≤ 1 - roundStage u := sub_nonneg.2 (smoothTransition.le_one _)
  have a0 : 0 ≤ flatStage u := smoothTransition.nonneg _
  have a1 : 0 ≤ 1 - flatStage u := sub_nonneg.2 (smoothTransition.le_one _)
  have hy := abs_meridianSlope_le hℓ hℓ' u θ
  have hl := abs_le.1 ((abs_slopeLog_le (hy.trans (by norm_num))).trans
    (div_le_div_of_nonneg_right hy (by norm_num)))
  have hs : |(1 - flatStage u) * Real.sin θ ^ 3 + flatStage u * Real.sin θ| ≤ 1 := by
    have h3 := abs_le.1 ((abs_pow (Real.sin θ) 3).trans_le
      (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)))
    rw [abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left h3.1 a1, mul_le_mul_of_nonneg_left h3.2 a1,
        mul_le_mul_of_nonneg_left (Real.sin_le_one θ) a0,
        mul_le_mul_of_nonneg_left (Real.neg_one_le_sin θ) a0]
  have hs' := abs_le.1 hs
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  set z := (1 - flatStage u) * Real.sin θ ^ 3 + flatStage u * Real.sin θ
  have hre : |(meridianLog ℓ u θ).re| ≤ 1 / 50 := by
    simp only [meridianLog]
    rw [abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left hl.1 g1, mul_le_mul_of_nonneg_left hl.2 g1,
        mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (mul_nonneg g0 hℓ),
        mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (mul_nonneg g0 hℓ),
        mul_le_mul_of_nonneg_left hℓ' g0]
  have him : |(meridianLog ℓ u θ).im| ≤ 3 / 100 := by
    simp only [meridianLog]
    rw [abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left hs'.1 (mul_nonneg g1 hℓ),
        mul_le_mul_of_nonneg_left hs'.2 (mul_nonneg g1 hℓ),
        mul_le_mul_of_nonneg_left (Real.sin_le_one θ) (mul_nonneg g0 hℓ),
        mul_le_mul_of_nonneg_left (Real.neg_one_le_sin θ) (mul_nonneg g0 hℓ),
        mul_le_mul_of_nonneg_left hℓ' g1, mul_le_mul_of_nonneg_left hℓ' g0]
  linarith

/-- The map `exp` moved towards `1 + id` differs from the translation by a contraction. -/
theorem norm_exp_sub_exp_sub_le {z z' : ℂ} (h : ‖z‖ ≤ 1 / 10) (h' : ‖z'‖ ≤ 1 / 10) :
    ‖Complex.exp z - Complex.exp z' - (z - z')‖ ≤ 3 / 4 * ‖z - z'‖ := by
  have hd : ‖z - z'‖ ≤ 1 / 5 := (norm_sub_le _ _).trans (by linarith)
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := z - z') (by linarith)
  have h2 := Complex.norm_exp_sub_one_le (x := z') (by linarith)
  have h3 : ‖Complex.exp z'‖ ≤ 6 / 5 := by
    have : ‖Complex.exp z'‖ ≤ ‖Complex.exp z' - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
    rw [norm_one] at this
    linarith
  have e : Complex.exp z - Complex.exp z' - (z - z') =
      Complex.exp z' * (Complex.exp (z - z') - 1 - (z - z')) +
        (Complex.exp z' - 1) * (z - z') := by
    rw [Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  nlinarith [mul_le_mul h3 h1 (norm_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg (z - z')), norm_nonneg (z - z')]

/-- The interpolated exponential at a point stays close to `1 + z`. -/
theorem norm_linearised_sub_le {z : ℂ} (h : ‖z‖ ≤ 1 / 10) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    ‖(1 - (β : ℂ)) * Complex.exp z + (β : ℂ) * (1 + z) - (1 + z)‖ ≤ ‖z‖ ^ 2 := by
  rw [show (1 - (β : ℂ)) * Complex.exp z + (β : ℂ) * (1 + z) - (1 + z) =
      ((1 - β : ℝ) : ℂ) * (Complex.exp z - 1 - z) by push_cast; ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
    (Complex.norm_exp_sub_one_sub_id_le (by linarith))

/-- Away from the first stage the logarithmic coordinate keeps away from `0`. -/
theorem norm_meridianLog_ge (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) {u : ℝ} (hu : flatStage u = 1) (θ : ℝ) :
    ℓ / 1700 ≤ ‖meridianLog ℓ u θ‖ := by
  have g0 : 0 ≤ roundStage u := smoothTransition.nonneg _
  have g1 : 0 ≤ 1 - roundStage u := sub_nonneg.2 (smoothTransition.le_one _)
  have hy := abs_meridianSlope_le hℓ.le hℓ' u θ
  have hyy := slopeLog_mul_ge (hy.trans (by norm_num))
  have hs : meridianSlope ℓ u θ = ℓ / 50 * Real.cos θ := by simp [meridianSlope, hu]; ring
  rw [hs] at hyy
  set c := Real.cos θ with hc
  set s := Real.sin θ with hs'
  have hre : (meridianLog ℓ u θ).re =
      (1 - roundStage u) * slopeLog (ℓ / 50 * c) + roundStage u * (ℓ / 300) * c := by
    simp [meridianLog, hs, ← hc]
  have him : (meridianLog ℓ u θ).im =
      (1 - roundStage u) * (ℓ / 100 - ℓ / 50 * s) - roundStage u * (ℓ / 300) * s := by
    simp [meridianLog, hu, ← hs']
  rcases le_or_gt (1 / 4) |c| with hc4 | hc4
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    have h1 : ℓ / 400 * c ^ 2 ≤ (meridianLog ℓ u θ).re * c := by
      rw [hre]
      have h2 : ℓ / 400 * c ^ 2 ≤ slopeLog (ℓ / 50 * c) * c := by
        refine le_of_mul_le_mul_left (a := ℓ / 50) ?_ (by linarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 g1, mul_nonneg g0 (mul_nonneg hℓ.le (sq_nonneg c))]
    have h3 := (le_abs_self _).trans_eq (abs_mul (meridianLog ℓ u θ).re c)
    refine le_of_mul_le_mul_right (a := |c|) ?_ (by linarith)
    nlinarith [sq_abs c, mul_le_mul_of_nonneg_right hc4 (mul_nonneg hℓ.le (abs_nonneg c))]
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have h2 : 15 / 16 ≤ s ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs c, abs_nonneg c]
    rcases le_total 0 s with h0 | h0
    · refine le_trans ?_ (neg_le_abs _)
      rw [him]
      have h3 : 9 / 10 ≤ s := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg g1 hℓ.le),
        mul_le_mul_of_nonneg_left h3 (mul_nonneg g0 hℓ.le), mul_nonneg g1 hℓ.le,
        mul_nonneg g0 hℓ.le]
    · refine le_trans ?_ (le_abs_self _)
      rw [him]
      have h3 : s ≤ -(9 / 10) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg g1 hℓ.le),
        mul_le_mul_of_nonneg_left h3 (mul_nonneg g0 hℓ.le), mul_nonneg g1 hℓ.le,
        mul_nonneg g0 hℓ.le]

variable {ρ : ℝ}

/-- The loop after the last but one stage: a combination of a point and a circle. -/
theorem meridianPage_of_grown {u : ℝ} (h : roundStage u = 1) (h' : linearStage u = 1)
    (θ : ℝ) : meridianPage ℓ ρ u θ = (((1 - growStage u) * strandRadius : ℝ) : ℂ) +
      (((1 - growStage u) * (strandRadius * (ℓ / 300)) + growStage u * ρ : ℝ) : ℂ) *
        ⟨Real.cos θ, -Real.sin θ⟩ := by
  have hZ : meridianLog ℓ u θ = ((ℓ / 300 : ℝ) : ℂ) * ⟨Real.cos θ, -Real.sin θ⟩ := by
    apply Complex.ext <;> simp [meridianLog, h]
  rw [meridianPage, h', hZ]
  push_cast
  ring

/-- The norm of a point of the unit circle, clockwise. -/
theorem norm_clockwise (θ : ℝ) : ‖(⟨Real.cos θ, -Real.sin θ⟩ : ℂ)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- The loops stay in the open unit disc. -/
theorem norm_meridianPage_lt (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (u θ : ℝ) :
    ‖meridianPage ℓ ρ u θ‖ < 1 := by
  obtain ⟨hb0, hb1⟩ := strandRadius_pos
  have e0 : 0 ≤ growStage u := smoothTransition.nonneg _
  have e1 : 0 ≤ 1 - growStage u := sub_nonneg.2 (smoothTransition.le_one _)
  have hZ := norm_meridianLog_le hℓ.le hℓ' u θ
  have hg : ‖(1 - (linearStage u : ℂ)) * Complex.exp (meridianLog ℓ u θ) +
      (linearStage u : ℂ) * (1 + meridianLog ℓ u θ)‖ ≤ 6 / 5 := by
    have h := norm_linearised_sub_le hZ (smoothTransition.nonneg (4 * u - 2))
      (smoothTransition.le_one _)
    refine (norm_le_norm_sub_add _ (1 + meridianLog ℓ u θ)).trans ?_
    have h1 := norm_add_le (1 : ℂ) (meridianLog ℓ u θ)
    rw [norm_one] at h1
    unfold linearStage
    nlinarith [norm_nonneg (meridianLog ℓ u θ)]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_clockwise, mul_one,
    show (1 - (growStage u : ℂ)) = ((1 - growStage u : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg e1, Real.norm_of_nonneg e0, Real.norm_of_nonneg hb0.le,
    Real.norm_of_nonneg hρ]
  rcases eq_or_lt_of_le e0 with h | h
  · rw [← h]
    nlinarith [mul_le_mul_of_nonneg_left hg hb0.le]
  · nlinarith [mul_le_mul_of_nonneg_left hg (mul_nonneg e1 hb0.le), mul_lt_mul_of_pos_left hρ' h]

/-- **The loops miss the bundle.** -/
theorem meridian_ne_bundle (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (hρ : strandRadius < ρ) (u θ : ℝ) {α : ℝ}
    (hα : |α| ≤ ℓ / 2000) :
    meridianPage ℓ ρ u θ ≠ strandRadius * Complex.exp ((α : ℂ) * I) := by
  obtain ⟨hb0, hb1⟩ := strandRadius_pos
  intro h
  have hb : (strandRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
  have hα1 : ‖Complex.exp ((α : ℂ) * I) - 1‖ ≤ |α| := by
    rw [mul_comm, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hZ := norm_meridianLog_le hℓ.le hℓ' u θ
  rcases stages_cases u with ⟨ha, hg, hl, he⟩ | ⟨ha, he⟩ | ⟨ha, hg, hl⟩
  · simp [meridianPage, hl, he, hb] at h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hre := congrArg Complex.re hm
    have him := congrArg Complex.im hm
    simp at hre him
    have hzi := abs_le.1 ((Complex.abs_im_le_norm _).trans hZ)
    have hα' := abs_le.1 hα
    have hm0 : m = 0 := by
      by_contra hm0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h2 : |(m : ℝ)| * (2 * π) ≤ 1 := by
        rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul, abs_le]
        constructor <;> linarith
      nlinarith [Real.pi_gt_three]
    subst hm0
    simp at him
    simp [meridianLog, hg] at hre him
    have hy0 : meridianSlope ℓ u θ = 0 := by
      have h3 := slopeLog_mul_ge ((abs_meridianSlope_le hℓ.le hℓ' u θ).trans (by norm_num))
      rw [hre, zero_mul] at h3
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have a0 : 0 ≤ flatStage u := smoothTransition.nonneg _
    rcases mul_eq_zero.1 hy0 with hc | hs
    · have hs2 : Real.sin θ ^ 2 = 1 := by
        linear_combination Real.sin_sq_add_cos_sq θ - Real.cos θ * hc
      rw [show Real.sin θ ^ 3 = Real.sin θ by linear_combination Real.sin θ * hs2,
        show (1 - flatStage u) * Real.sin θ + flatStage u * Real.sin θ = Real.sin θ by ring] at him
      rcases sq_eq_one_iff.1 hs2 with h1 | h1 <;> rw [h1] at him <;> linarith
    · have hs0 : Real.sin θ ≤ 0 := by nlinarith [mul_nonneg a0 hℓ.le]
      have h3 : Real.sin θ ^ 3 ≤ 0 := by nlinarith [sq_nonneg (Real.sin θ)]
      have h4 : (1 - flatStage u) * Real.sin θ ^ 3 + flatStage u * Real.sin θ ≤ 0 := by
        nlinarith
      nlinarith
  · simp [meridianPage, he, hb] at h
    have hge := norm_meridianLog_ge hℓ hℓ' ha θ
    have h2 := norm_linearised_sub_le hZ (smoothTransition.nonneg (4 * u - 2))
      (smoothTransition.le_one _)
    unfold linearStage at h
    rw [h] at h2
    have h3 : ‖meridianLog ℓ u θ‖ ≤ ‖Complex.exp ((α : ℂ) * I) - 1‖ +
        ‖Complex.exp ((α : ℂ) * I) - (1 + meridianLog ℓ u θ)‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      congr 1
      ring
    nlinarith [norm_nonneg (meridianLog ℓ u θ)]
  · rw [meridianPage_of_grown hg hl] at h
    set e := growStage u
    have e0 : 0 ≤ e := smoothTransition.nonneg _
    have e1 : 0 ≤ 1 - e := sub_nonneg.2 (smoothTransition.le_one _)
    set r := (1 - e) * (strandRadius * (ℓ / 300)) + e * ρ
    have hr : 0 ≤ r := by
      simp only [r]
      nlinarith [mul_nonneg e1 (mul_nonneg hb0.le hℓ.le), mul_nonneg e0 (hb0.trans hρ).le]
    have h2 : ‖(strandRadius : ℂ) * Complex.exp ((α : ℂ) * I) -
        (((1 - e) * strandRadius : ℝ) : ℂ)‖ = r := by
      rw [← h, add_sub_cancel_left, norm_mul, norm_clockwise, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr]
    have h3 : ‖(strandRadius : ℂ) * Complex.exp ((α : ℂ) * I) -
        (((1 - e) * strandRadius : ℝ) : ℂ)‖ ≤ strandRadius * |α| * (1 - e) + e * strandRadius := by
      rw [show (strandRadius : ℂ) * Complex.exp ((α : ℂ) * I) -
          (((1 - e) * strandRadius : ℝ) : ℂ) =
          (((1 - e) * strandRadius : ℝ) : ℂ) * (Complex.exp ((α : ℂ) * I) - 1) +
            ((e * strandRadius : ℝ) : ℂ) * Complex.exp ((α : ℂ) * I) by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg e1 hb0.le), Real.norm_of_nonneg (mul_nonneg e0 hb0.le)]
      nlinarith [mul_le_mul_of_nonneg_left hα1 (mul_nonneg e1 hb0.le)]
    rw [h2] at h3
    simp only [r] at h3
    rcases eq_or_lt_of_le e0 with h4 | h4
    · rw [← h4] at h3
      nlinarith [mul_le_mul_of_nonneg_left hα hb0.le, mul_pos hb0 hℓ]
    · nlinarith [mul_lt_mul_of_pos_left hρ h4, mul_le_mul_of_nonneg_left hα (mul_nonneg e1 hb0.le),
        mul_nonneg (mul_nonneg e1 hb0.le) hℓ.le]

/-- The period `2π` gives back the parameter from its cosine and sine. -/
theorem exists_int_of_cos_sin_eq {θ θ' : ℝ} (hc : Real.cos θ = Real.cos θ')
    (hs : Real.sin θ = Real.sin θ') : ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by linarith⟩

/-- A combination of a sine and its cube with positive total weight determines the sine. -/
theorem eq_of_cube_combination {a s s' : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : (1 - a) * s ^ 3 + a * s = (1 - a) * s' ^ 3 + a * s') : s = s' := by
  by_contra hne
  have : (s - s') * ((1 - a) * (s ^ 2 + s * s' + s' ^ 2) + a) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact hne (by linarith)
  · rcases eq_or_lt_of_le ha0 with rfl | ha
    · exact hne (by nlinarith [sq_nonneg (s + s'), sq_nonneg s, sq_nonneg s'])
    · nlinarith [sq_nonneg (s + s'), sq_nonneg s, sq_nonneg s', sub_nonneg.2 ha1]

/-- **Each loop is embedded.** -/
theorem meridian_injective (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (hρ : 0 < ρ) (t₀ : ℝ) {u θ θ' : ℝ}
    (ht : meridianAngle ℓ t₀ u θ = meridianAngle ℓ t₀ u θ')
    (hw : meridianPage ℓ ρ u θ = meridianPage ℓ ρ u θ') :
    ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  obtain ⟨hb0, -⟩ := strandRadius_pos
  have hb : (strandRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
  have hZ := norm_meridianLog_le hℓ.le hℓ' u θ
  have hZ' := norm_meridianLog_le hℓ.le hℓ' u θ'
  rcases stages_cases u with ⟨ha, hg, hl, he⟩ | ⟨ha, he⟩ | ⟨ha, hg, hl⟩
  · have hc : Real.cos θ = Real.cos θ' :=
      mul_left_cancel₀ (mul_pos (sub_pos.2 ha) hℓ).ne' (by simpa [meridianAngle] using ht)
    simp [meridianPage, hl, he, hb] at hw
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    have him := congrArg Complex.im hm
    simp at him
    have h1 := abs_le.1 ((Complex.abs_im_le_norm _).trans hZ)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hZ')
    have hm0 : m = 0 := by
      by_contra hm0
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have h3 : |(m : ℝ)| * (2 * π) ≤ 1 := by
        rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul, abs_le]
        constructor <;> linarith
      nlinarith [Real.pi_gt_three]
    subst hm0
    simp [meridianLog, hg] at him
    exact exists_int_of_cos_sin_eq hc (eq_of_cube_combination (smoothTransition.nonneg _) ha.le
      (him.resolve_right hℓ.ne'))
  · simp [meridianPage, he, hb] at hw
    have hkey : meridianLog ℓ u θ = meridianLog ℓ u θ' := by
      by_contra hne
      have h := norm_exp_sub_exp_sub_le hZ hZ'
      have h2 : meridianLog ℓ u θ - meridianLog ℓ u θ' = -(((1 - linearStage u : ℝ) : ℂ) *
          (Complex.exp (meridianLog ℓ u θ) - Complex.exp (meridianLog ℓ u θ') -
            (meridianLog ℓ u θ - meridianLog ℓ u θ'))) := by
        push_cast
        linear_combination hw
      have h3 := congrArg norm h2
      have hl1 : 0 ≤ 1 - linearStage u := sub_nonneg.2 (smoothTransition.le_one _)
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl1] at h3
      have h4 : 0 < ‖meridianLog ℓ u θ - meridianLog ℓ u θ'‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h5 : 0 ≤ linearStage u := smoothTransition.nonneg _
      nlinarith [norm_nonneg (Complex.exp (meridianLog ℓ u θ) -
        Complex.exp (meridianLog ℓ u θ') - (meridianLog ℓ u θ - meridianLog ℓ u θ'))]
    have g0 : 0 ≤ roundStage u := smoothTransition.nonneg _
    have g1 : 0 ≤ 1 - roundStage u := sub_nonneg.2 (smoothTransition.le_one _)
    refine exists_int_of_cos_sin_eq ?_ ?_
    · have hre := congrArg Complex.re hkey
      simp [meridianLog, meridianSlope, ha] at hre
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := slopeLog_strictMonoOn
          (show Real.cos θ * (ℓ / 50) < 3 by nlinarith [Real.cos_le_one θ])
          (show Real.cos θ' * (ℓ / 50) < 3 by nlinarith [Real.cos_le_one θ'])
          (mul_lt_mul_of_pos_right hlt (by positivity))
        nlinarith [mul_le_mul_of_nonneg_left h1.le g1, mul_lt_mul_of_pos_left hlt hℓ,
          mul_le_mul_of_nonneg_left hlt.le (mul_nonneg g0 hℓ.le)]
      · have h1 := slopeLog_strictMonoOn
          (show Real.cos θ' * (ℓ / 50) < 3 by nlinarith [Real.cos_le_one θ'])
          (show Real.cos θ * (ℓ / 50) < 3 by nlinarith [Real.cos_le_one θ])
          (mul_lt_mul_of_pos_right hlt (by positivity))
        nlinarith [mul_le_mul_of_nonneg_left h1.le g1, mul_lt_mul_of_pos_left hlt hℓ,
          mul_le_mul_of_nonneg_left hlt.le (mul_nonneg g0 hℓ.le)]
    · have him := congrArg Complex.im hkey
      simp [meridianLog, ha] at him
      refine mul_left_cancel₀ (show (1 - roundStage u) * (ℓ / 50) + roundStage u * (ℓ / 300) ≠ 0
        from ne_of_gt ?_) (by linarith)
      nlinarith [mul_nonneg g0 hℓ.le]
  · rw [meridianPage_of_grown hg hl, meridianPage_of_grown hg hl, add_left_cancel_iff] at hw
    have e0 : 0 ≤ growStage u := smoothTransition.nonneg _
    have e1 : growStage u ≤ 1 := smoothTransition.le_one _
    have hr : (1 - growStage u) * (strandRadius * (ℓ / 300)) + growStage u * ρ ≠ 0 := by
      refine ne_of_gt ?_
      rcases eq_or_lt_of_le e0 with h | h
      · rw [← h]
        nlinarith
      · nlinarith [mul_pos h hρ, mul_nonneg (sub_nonneg.2 e1) (mul_nonneg hb0.le hℓ.le)]
    have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) hw
    simp [Complex.ext_iff] at this
    exact exists_int_of_cos_sin_eq this.1 this.2

/-! ### Derivatives -/

/-- A complex curve is differentiated coordinate by coordinate. -/
theorem hasDerivAt_complexMk {f g : ℝ → ℝ} {f' g' θ : ℝ} (hf : HasDerivAt f f' θ)
    (hg : HasDerivAt g g' θ) : HasDerivAt (fun s => (⟨f s, g s⟩ : ℂ)) ⟨f', g'⟩ θ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt θ (HasDerivAt.prodMk hf hg)

/-- The logarithmic coordinate has a derivative. -/
theorem hasDerivAt_meridianLog (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (u θ : ℝ) :
    HasDerivAt (fun s => meridianLog ℓ u s)
      ⟨(1 - roundStage u) * (((1 - flatStage u) * (3 / 50) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
            flatStage u * (ℓ / 50) * Real.sin θ) / (2 * (3 - meridianSlope ℓ u θ))) -
          roundStage u * (ℓ / 300) * Real.sin θ,
        -((1 - roundStage u) * (ℓ / 50) *
            ((1 - flatStage u) * (3 * Real.sin θ ^ 2) + flatStage u) * Real.cos θ) -
          roundStage u * (ℓ / 300) * Real.cos θ⟩ θ := by
  have hy : meridianSlope ℓ u θ < 3 := by
    linarith [(abs_le.1 (abs_meridianSlope_le hℓ hℓ' u θ)).2]
  have hcos := Real.hasDerivAt_cos θ
  have hsin := Real.hasDerivAt_sin θ
  have hY : HasDerivAt (fun s => meridianSlope ℓ u s)
      ((1 - flatStage u) * (3 / 50) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
        flatStage u * (ℓ / 50) * Real.sin θ) θ := by
    have := hcos.fun_mul ((hsin.const_mul ((1 - flatStage u) * (3 / 50))).add_const
      (flatStage u * (ℓ / 50)))
    refine this.congr_deriv ?_
    ring
  have hl := (((hY.div_const 3).const_sub 1).log (by linarith)).fun_neg.div_const 2
  have hre := (hl.const_mul (1 - roundStage u)).fun_add
    (hcos.const_mul (roundStage u * (ℓ / 300)))
  have him := ((((hsin.fun_pow 3).const_mul (1 - flatStage u)).fun_add
    (hsin.const_mul (flatStage u))).const_mul (ℓ / 50)).const_sub (ℓ / 100)
    |>.const_mul (1 - roundStage u) |>.fun_sub (hsin.const_mul (roundStage u * (ℓ / 300)))
  refine (hasDerivAt_complexMk hre him).congr_deriv ?_
  have : (3 : ℝ) - meridianSlope ℓ u θ ≠ 0 := by linarith
  apply Complex.ext
  · field_simp
    ring
  · simp
    ring

/-- The page coordinate has the derivative given by the chain rule. -/
theorem hasDerivAt_meridianPage {Z' : ℂ} {u θ : ℝ}
    (hZ : HasDerivAt (fun s => meridianLog ℓ u s) Z' θ) :
    HasDerivAt (fun s => meridianPage ℓ ρ u s)
      ((1 - (growStage u : ℂ)) * strandRadius *
          (((1 - (linearStage u : ℂ)) * Complex.exp (meridianLog ℓ u θ) + (linearStage u : ℂ)) *
            Z') +
        (growStage u : ℂ) * ρ * ⟨-Real.sin θ, -Real.cos θ⟩) θ := by
  have hc : HasDerivAt (fun s => (⟨Real.cos s, -Real.sin s⟩ : ℂ))
      ⟨-Real.sin θ, -Real.cos θ⟩ θ := by
    exact hasDerivAt_complexMk (Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ).neg
  have := ((((hZ.cexp).const_mul (1 - (linearStage u : ℂ))).fun_add
    ((hZ.const_add 1).const_mul (linearStage u : ℂ))).const_mul
      ((1 - (growStage u : ℂ)) * strandRadius)).fun_add (hc.const_mul ((growStage u : ℂ) * ρ))
  refine this.congr_deriv ?_
  ring

/-- **Each loop is immersed**: the angle or the page coordinate moves. -/
theorem meridian_immersed (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (hρ : 0 < ρ) (t₀ u θ : ℝ) :
    deriv (meridianAngle ℓ t₀ u) θ ≠ 0 ∨ deriv (meridianPage ℓ ρ u) θ ≠ 0 := by
  obtain ⟨hb0, -⟩ := strandRadius_pos
  have hZ := norm_meridianLog_le hℓ.le hℓ' u θ
  have hy := abs_le.1 (abs_meridianSlope_le hℓ.le hℓ' u θ)
  have hd := hasDerivAt_meridianLog hℓ.le hℓ' u θ
  have hp := (hasDerivAt_meridianPage (ρ := ρ) hd).deriv
  have ht : deriv (meridianAngle ℓ t₀ u) θ = -((1 - flatStage u) * ℓ * Real.sin θ) := by
    have := ((Real.hasDerivAt_cos θ).const_mul ((1 - flatStage u) * ℓ)).const_add t₀
    rw [show meridianAngle ℓ t₀ u = fun s => t₀ + (1 - flatStage u) * ℓ * Real.cos s from rfl,
      this.deriv]
    ring
  rw [ht, show deriv (meridianPage ℓ ρ u) θ = _ from hp]
  have g0 : 0 ≤ roundStage u := smoothTransition.nonneg _
  have g1 : 0 ≤ 1 - roundStage u := sub_nonneg.2 (smoothTransition.le_one _)
  have hsc := Real.sin_sq_add_cos_sq θ
  -- the exponential factor does not vanish
  have hfac : (1 - (linearStage u : ℂ)) * Complex.exp (meridianLog ℓ u θ) + (linearStage u : ℂ)
      ≠ 0 := by
    intro h
    have h1 : ‖((1 - linearStage u : ℝ) : ℂ) * (Complex.exp (meridianLog ℓ u θ) - 1)‖ = 1 := by
      rw [show ((1 - linearStage u : ℝ) : ℂ) * (Complex.exp (meridianLog ℓ u θ) - 1) = -1 by
        push_cast; linear_combination h, norm_neg, norm_one]
    have hl1 : 0 ≤ 1 - linearStage u := sub_nonneg.2 (smoothTransition.le_one _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl1] at h1
    have h2 := Complex.norm_exp_sub_one_le (x := meridianLog ℓ u θ) (by linarith)
    nlinarith [norm_nonneg (Complex.exp (meridianLog ℓ u θ) - 1),
      smoothTransition.nonneg (4 * u - 2), show linearStage u = smoothTransition (4 * u - 2) from rfl]
  rcases stages_cases u with ⟨ha, hg, hl, he⟩ | ⟨ha, he⟩ | ⟨ha, hg, hl⟩
  · by_cases hs : Real.sin θ = 0
    swap
    · exact Or.inl (by simp [hs, hℓ.ne', sub_ne_zero.2 ha.ne'])
    refine Or.inr ?_
    simp only [he, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, one_mul]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 hb0.ne') (mul_ne_zero hfac ?_)
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    have hc2 : Real.cos θ ^ 2 = 1 := by rw [hs] at hsc; linarith
    have hc0 : Real.cos θ ≠ 0 := fun h => by rw [h] at hc2; norm_num at hc2
    have hy3 : (3 : ℝ) - meridianSlope ℓ u θ ≠ 0 := by linarith
    simp [hg, hs, hℓ.ne', hc0] at him
    simp [hg, hs, him, hc0, hy3] at hre
  · refine Or.inr ?_
    simp only [he, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, one_mul]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 hb0.ne') (mul_ne_zero hfac ?_)
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [ha] at hre him
    have hpos : 0 < (1 - roundStage u) * (ℓ / 50) + roundStage u * (ℓ / 300) := by
      nlinarith [mul_nonneg g0 hℓ.le]
    have hc0 : Real.cos θ = 0 := by
      refine (mul_eq_zero.1 (?_ : ((1 - roundStage u) * (ℓ / 50) + roundStage u * (ℓ / 300)) *
        Real.cos θ = 0)).resolve_left hpos.ne'
      linarith
    have hy0 : meridianSlope ℓ u θ = 0 := by simp [meridianSlope, hc0]
    rw [hy0] at hre
    have hs0 : Real.sin θ = 0 := by
      refine (mul_eq_zero.1 (?_ : ((1 - roundStage u) * (ℓ / 300) + roundStage u * (ℓ / 300)) *
        Real.sin θ = 0)).resolve_left (by nlinarith)
      linarith
    simp [hs0, hc0] at hsc
  · refine Or.inr ?_
    have hZ' : (⟨(1 - roundStage u) * (((1 - flatStage u) * (3 / 50) *
          (Real.cos θ ^ 2 - Real.sin θ ^ 2) - flatStage u * (ℓ / 50) * Real.sin θ) /
            (2 * (3 - meridianSlope ℓ u θ))) - roundStage u * (ℓ / 300) * Real.sin θ,
        -((1 - roundStage u) * (ℓ / 50) *
            ((1 - flatStage u) * (3 * Real.sin θ ^ 2) + flatStage u) * Real.cos θ) -
          roundStage u * (ℓ / 300) * Real.cos θ⟩ : ℂ) =
        ((ℓ / 300 : ℝ) : ℂ) * ⟨-Real.sin θ, -Real.cos θ⟩ := by
      apply Complex.ext <;> simp [hg]
    rw [hZ', hl, show (1 - (growStage u : ℂ)) * strandRadius *
        (((1 - ((1 : ℝ) : ℂ)) * Complex.exp (meridianLog ℓ u θ) + ((1 : ℝ) : ℂ)) *
          (((ℓ / 300 : ℝ) : ℂ) * ⟨-Real.sin θ, -Real.cos θ⟩)) +
        (growStage u : ℂ) * ρ * ⟨-Real.sin θ, -Real.cos θ⟩ =
        ((((1 - growStage u) * (strandRadius * (ℓ / 300)) + growStage u * ρ : ℝ)) : ℂ) *
          ⟨-Real.sin θ, -Real.cos θ⟩ by push_cast; ring]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) ?_
    · have e0 : 0 ≤ growStage u := smoothTransition.nonneg _
      have e1 : growStage u ≤ 1 := smoothTransition.le_one _
      rcases eq_or_lt_of_le e0 with h | h
      · rw [← h]
        nlinarith
      · nlinarith [mul_pos h hρ, mul_nonneg (sub_nonneg.2 e1) (mul_nonneg hb0.le hℓ.le)]
    · intro h
      simp [Complex.ext_iff] at h
      simp [h.1, h.2] at hsc

/-- **The first loop is Legendrian** in page coordinates. -/
theorem meridian_contact (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1) (t₀ θ : ℝ) :
    (meridianPage ℓ ρ 0 θ).re * (deriv (meridianPage ℓ ρ 0) θ).im -
        (meridianPage ℓ ρ 0 θ).im * (deriv (meridianPage ℓ ρ 0) θ).re +
      (1 - 3 * ((meridianPage ℓ ρ 0 θ).re ^ 2 + (meridianPage ℓ ρ 0 θ).im ^ 2)) *
        deriv (meridianAngle ℓ t₀ 0) θ = 0 := by
  have h0 : flatStage 0 = 0 ∧ roundStage 0 = 0 ∧ linearStage 0 = 0 ∧ growStage 0 = 0 :=
    ⟨smoothTransition.zero_of_nonpos (by norm_num), smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (by norm_num), smoothTransition.zero_of_nonpos (by norm_num)⟩
  obtain ⟨h1, h2, h3, h4⟩ := h0
  have hy : (3 : ℝ) - meridianSlope ℓ 0 θ ≠ 0 := by
    linarith [(abs_le.1 (abs_meridianSlope_le hℓ.le hℓ' 0 θ)).2]
  have hd := hasDerivAt_meridianLog hℓ.le hℓ' 0 θ
  have hp := (hasDerivAt_meridianPage (ρ := ρ) hd).deriv
  have ht : deriv (meridianAngle ℓ t₀ 0) θ = -(ℓ * Real.sin θ) := by
    have := ((Real.hasDerivAt_cos θ).const_mul ℓ).const_add t₀
    rw [show meridianAngle ℓ t₀ 0 = fun s => t₀ + ℓ * Real.cos s by
      funext s; simp [meridianAngle, h1], this.deriv]
    ring
  have hw : meridianPage ℓ ρ 0 θ =
      (strandRadius : ℂ) * Complex.exp (meridianLog ℓ 0 θ) := by simp [meridianPage, h3, h4]
  rw [ht, show deriv (meridianPage ℓ ρ 0) θ = _ from hp, hw]
  set E := Complex.exp (meridianLog ℓ 0 θ) with hE
  have hEn : E.re ^ 2 + E.im ^ 2 = 3 / (3 - meridianSlope ℓ 0 θ) := by
    have hpos : (0 : ℝ) < 1 - meridianSlope ℓ 0 θ / 3 := by
      linarith [(abs_le.1 (abs_meridianSlope_le hℓ.le hℓ' 0 θ)).2]
    rw [show E.re ^ 2 + E.im ^ 2 = ‖E‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring,
      hE, Complex.norm_exp, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (meridianLog ℓ 0 θ).re = -Real.log (1 - meridianSlope ℓ 0 θ / 3) by
      simp [meridianLog, h2, slopeLog]; ring, Real.exp_neg, Real.exp_log hpos]
    field_simp
  simp only [h1, h2, h3, h4, Complex.ofReal_zero, sub_zero, zero_mul, add_zero, one_mul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hb := strandRadius_sq
  have hs : meridianSlope ℓ 0 θ = Real.cos θ * (3 / 50) * Real.sin θ := by
    simp [meridianSlope, h1]; ring
  field_simp at hEn
  linear_combination (3 * (E.re ^ 2 + E.im ^ 2) * ℓ * Real.sin θ -
      (E.re ^ 2 + E.im ^ 2) * (3 * (ℓ / 50)) * Real.sin θ ^ 2 * Real.cos θ) * hb +
    (ℓ * Real.sin θ / 3) * hEn + (ℓ * Real.sin θ * (E.re ^ 2 + E.im ^ 2) / 3) * hs

end Lasagna.EndLinkModel
