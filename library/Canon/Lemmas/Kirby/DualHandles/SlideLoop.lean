/-
The loop of translations of a slide near the inside of the circle.
-/
import Canon.Lemmas.Kirby.DualHandles.PagePoint
import Canon.Lemmas.Kirby.DualHandles.RoundSquare
import Canon.Lemmas.Knot.Polygon.SmoothParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The loop of a slide

In the chart of the sphere from the pole the slide translates by `slideRadius * (e^{iφ} - 1)`,
where `φ` climbs from `0` to `2π` while the rescaled sine of the page angle passes `[-1/4, 1/4]`.
The chart points of the strands are within `23/1000` of `slideRadius`; hence so are the translated
points from the circle of that radius, and their flat points rotate with `φ`.

## Main definitions

* `Kirby.DualHandles.slideAngle`, `Kirby.DualHandles.strandPole`, `Kirby.DualHandles.slidPole`,
  `Kirby.DualHandles.slideVec`: the angle, the chart points, the translation as a function of the
  direction of the page.

## Main results

* `Kirby.DualHandles.inner_flat_lt`: flat points of translated chart points are in the order of
  the offsets, along every direction near twice the angle.
-/

open Real PolyLink MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace Kirby.DualHandles

/-- The piecewise linear angle: one turn while the argument passes `[-1/4, 1/4]`. -/
def rampAngle (σ : ℝ) : ℝ := 2 * π * max 0 (min 1 (2 * σ + 1 / 2))

/-- The bump that smooths the angle. -/
def rampBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2000, 1 / 1000, by norm_num, by norm_num⟩

/-- The smooth angle. -/
def slideAngle (σ : ℝ) : ℝ := Knot.mollify rampBump rampAngle σ

/-- The piecewise linear angle is continuous. -/
theorem continuous_rampAngle : Continuous rampAngle := by
  unfold rampAngle
  fun_prop

/-- The slope of the piecewise linear angle is at most `4π`. -/
theorem abs_rampAngle_sub_le (x y : ℝ) : |rampAngle y - rampAngle x| ≤ 4 * π * |y - x| := by
  unfold rampAngle
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  have h1 : |max 0 (min 1 (2 * y + 1 / 2)) - max 0 (min 1 (2 * x + 1 / 2))| ≤ 2 * |y - x| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show 2 * y + 1 / 2 - (2 * x + 1 / 2) = 2 * (y - x) by ring, abs_mul, abs_two]
  nlinarith [Real.pi_pos]

/-- The smooth angle is smooth. -/
theorem contDiff_slideAngle : ContDiff ℝ ∞ slideAngle :=
  Knot.contDiff_mollify rampBump continuous_rampAngle

/-- The smooth angle is near the piecewise linear one. -/
theorem abs_slideAngle_sub_le (σ : ℝ) : |slideAngle σ - rampAngle σ| ≤ 13 / 1000 := by
  have h := Knot.norm_mollify_sub_le rampBump continuous_rampAngle (x := σ) (ε := 13 / 1000)
    fun y hy => by
      rw [Real.norm_eq_abs]
      refine (abs_rampAngle_sub_le σ y).trans ?_
      have : |y - σ| ≤ 1 / 1000 := hy.le
      nlinarith [Real.pi_pos, Real.pi_lt_d2, abs_nonneg (y - σ)]
  rwa [Real.norm_eq_abs] at h

/-- The slope of the smooth angle is at most `4π`. -/
theorem abs_slideAngle_diff_le (x y : ℝ) : |slideAngle y - slideAngle x| ≤ 4 * π * |y - x| := by
  have hi := Knot.integrable_mollify rampBump continuous_rampAngle
  unfold slideAngle
  rw [Knot.mollify_apply, Knot.mollify_apply, ← integral_sub (hi y) (hi x), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((rampBump.integrable_normed).mul_const (4 * π * |y - x|)) ?_).trans (le_of_eq ?_)
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [smul_eq_mul, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (rampBump.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (rampBump.nonneg_normed t)
    have := abs_rampAngle_sub_le (x - t) (y - t)
    rwa [sub_sub_sub_cancel_right] at this
  · rw [integral_mul_const, rampBump.integral_normed, one_mul]

/-- Below `-251/1000` the angle is zero. -/
theorem slideAngle_of_le {σ : ℝ} (h : σ ≤ -(251 / 1000)) : slideAngle σ = 0 := by
  have e : ∀ y ≤ (-(1 / 4) : ℝ), rampAngle y = 0 := fun y hy => by
    rw [rampAngle, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  rw [slideAngle, Knot.mollify_eq_of_affine rampBump (u := 0) fun y hy => ?_]
  · exact e σ (by linarith)
  · have h' : |y - σ| ≤ 1 / 1000 := hy
    rw [e y (by linarith [(abs_le.1 h').2]), e σ (by linarith)]
    simp

/-- Above `251/1000` the angle is a full turn. -/
theorem slideAngle_of_ge {σ : ℝ} (h : 251 / 1000 ≤ σ) : slideAngle σ = 2 * π := by
  have e : ∀ y, (1 / 4 : ℝ) ≤ y → rampAngle y = 2 * π := fun y hy => by
    rw [rampAngle, min_eq_left (by linarith), max_eq_right (by norm_num), mul_one]
  rw [slideAngle, Knot.mollify_eq_of_affine rampBump (u := 0) fun y hy => ?_]
  · exact e σ (by linarith)
  · have h' : |y - σ| ≤ 1 / 1000 := hy
    rw [e y (by linarith [(abs_le.1 h').1]), e σ (by linarith)]
    simp

/-- The chart radius of the bundle of strands. -/
def slideRadius : ℝ := 23 / 20

/-- The chart point of the strand through `(x / 1000000, 0)`. -/
def strandPole (x : ℤ) : ℝ := √((3 / ((x : ℝ) / 1000000) ^ 2 - 5) / 4)

/-- The chart points are near the radius. -/
theorem strandPole_mem {x : ℤ} (hx : 535000 ≤ x ∧ x ≤ 545000) :
    strandPole x ∈ Set.Icc (slideRadius - 23 / 1000) (slideRadius + 23 / 1000) := by
  have h1 : (535000 : ℝ) ≤ x := by exact_mod_cast hx.1
  have h2 : (x : ℝ) ≤ 545000 := by exact_mod_cast hx.2
  have hl : (535 / 1000 : ℝ) ^ 2 ≤ ((x : ℝ) / 1000000) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hu : ((x : ℝ) / 1000000) ^ 2 ≤ (545 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hp : (0 : ℝ) < ((x : ℝ) / 1000000) ^ 2 := lt_of_lt_of_le (by norm_num) hl
  have k1 : 3 / (545 / 1000 : ℝ) ^ 2 ≤ 3 / ((x : ℝ) / 1000000) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hp hu
  have k2 : 3 / ((x : ℝ) / 1000000) ^ 2 ≤ 3 / (535 / 1000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  norm_num at k1 k2
  unfold strandPole slideRadius
  constructor
  · rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  · rw [Real.sqrt_le_left (by norm_num)]
    norm_num
    linarith

/-- Different strands have different chart points. -/
theorem strandPole_lt {x x' : ℤ} (hx : 535000 ≤ x ∧ x ≤ 545000)
    (hx' : 535000 ≤ x' ∧ x' ≤ 545000)
    (h : x' < x) : strandPole x < strandPole x' := by
  have h1 : (535000 : ℝ) ≤ x' := by exact_mod_cast hx'.1
  have h2 : (x' : ℝ) < x := by exact_mod_cast h
  have h3 : (x : ℝ) ≤ 545000 := by exact_mod_cast hx.2
  have hlt : ((x' : ℝ) / 1000000) ^ 2 < ((x : ℝ) / 1000000) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have hp : (0 : ℝ) < ((x' : ℝ) / 1000000) ^ 2 := by positivity
  have k := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) hp hlt
  have k0 : 5 < 3 / ((x : ℝ) / 1000000) ^ 2 := by
    rw [lt_div_iff₀ (hp.trans hlt)]
    have : ((x : ℝ) / 1000000) ^ 2 ≤ (545 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith [show (5 : ℝ) * (545 / 1000) ^ 2 < 3 by norm_num]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- The chart point `r` translated by the loop at angle `φ`. -/
def slidPole (φ r : ℝ) : ℂ :=
  ⟨slideRadius * cos φ + (r - slideRadius), slideRadius * sin φ⟩

/-- The square of the norm of a translated point. -/
theorem norm_sq_slidPole (φ r : ℝ) : ‖slidPole φ r‖ ^ 2 =
    slideRadius ^ 2 + (r - slideRadius) ^ 2 + 2 * slideRadius * (r - slideRadius) * cos φ := by
  rw [Complex.sq_norm, Complex.normSq_apply, slidPole]
  linear_combination slideRadius ^ 2 * sin_sq_add_cos_sq φ

/-- Translated points stay near the circle of the radius. -/
theorem norm_slidPole_mem {r : ℝ} (hr : |r - slideRadius| ≤ 23 / 1000) (φ : ℝ) :
    ‖slidPole φ r‖ ∈ Set.Icc (1127 / 1000 : ℝ) (1173 / 1000) := by
  have h := norm_sq_slidPole φ r
  have hr' := abs_le.1 hr
  have hc := abs_le.1 (Real.abs_cos_le_one φ)
  have hd : |(r - slideRadius) * cos φ| ≤ 23 / 1000 := by
    rw [abs_mul]
    calc |r - slideRadius| * |cos φ| ≤ 23 / 1000 * 1 :=
          mul_le_mul hr (Real.abs_cos_le_one φ) (abs_nonneg _) (by norm_num)
      _ = 23 / 1000 := by norm_num
  have hsq : (r - slideRadius) ^ 2 * cos φ ^ 2 ≤ (r - slideRadius) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have hd' := abs_le.1 hd
  have hsd : (r - slideRadius) ^ 2 ≤ (23 / 1000) ^ 2 := by nlinarith
  unfold slideRadius at *
  constructor <;> nlinarith [norm_nonneg (slidPole φ r), sq_nonneg (r - 23 / 20)]

/-- The flat points of translated points. -/
theorem norm_sq_flat_slidPole_mem {r : ℝ} (hr : |r - slideRadius| ≤ 23 / 1000) (φ : ℝ) :
    ‖flatOfPole (slidPole φ r)‖ ^ 2 ∈ Set.Icc (28 / 100 : ℝ) (30 / 100) := by
  obtain ⟨h1, h2⟩ := norm_slidPole_mem hr φ
  rw [norm_sq_flatOfPole (norm_pos_iff.1 (by linarith))]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The flat points change slowly with the angle. -/
theorem abs_flat_slidPole_sub_le {r : ℝ} (hr : |r - slideRadius| ≤ 23 / 1000) (φ ψ : ℝ) :
    |‖flatOfPole (slidPole ψ r)‖ ^ 2 - ‖flatOfPole (slidPole φ r)‖ ^ 2| ≤
      1 / 100 * |ψ - φ| := by
  obtain ⟨h1, h2⟩ := norm_slidPole_mem hr φ
  obtain ⟨k1, k2⟩ := norm_slidPole_mem hr ψ
  rw [norm_sq_flatOfPole (norm_pos_iff.1 (by linarith)),
    norm_sq_flatOfPole (norm_pos_iff.1 (by linarith))]
  set q := ‖slidPole φ r‖ ^ 2 with hq
  set q' := ‖slidPole ψ r‖ ^ 2 with hq'
  have e : q' - q = 2 * slideRadius * (r - slideRadius) * (cos ψ - cos φ) := by
    rw [hq, hq', norm_sq_slidPole, norm_sq_slidPole]
    ring
  have hd : |q' - q| ≤ 6 / 100 * |ψ - φ| := by
    rw [e, abs_mul, abs_mul]
    refine mul_le_mul ?_ (Real.abs_cos_sub_cos_le (x := ψ) (y := φ)) (abs_nonneg _) (by norm_num)
    rw [show |2 * slideRadius| = (23 : ℝ) / 10 by unfold slideRadius; norm_num]
    nlinarith [abs_nonneg (r - slideRadius)]
  have hq1 : (1127 / 1000 : ℝ) ^ 2 ≤ q := pow_le_pow_left₀ (by norm_num) h1 2
  have hq2 : (1127 / 1000 : ℝ) ^ 2 ≤ q' := pow_le_pow_left₀ (by norm_num) k1 2
  have hden : (100 : ℝ) ≤ (4 * q' + 5) * (4 * q + 5) := by nlinarith
  rw [show 3 / (4 * q' + 5) - 3 / (4 * q + 5) =
      12 * (q - q') / ((4 * q' + 5) * (4 * q + 5)) by
    rw [div_sub_div _ _ (by positivity) (by positivity)]; ring_nf,
    abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_sub_comm,
    abs_of_pos (by positivity : 0 < (4 * q' + 5) * (4 * q + 5)), div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hden (abs_nonneg (ψ - φ)), abs_nonneg (q' - q)]

/-- The pairing of two plane vectors. -/
def planeDot (p q : ℂ) : ℝ := p.re * q.re + p.im * q.im

/-- The pairing is bounded by the norms. -/
theorem abs_planeDot_le (p q : ℂ) : |planeDot p q| ≤ ‖p‖ * ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    planeDot]
  nlinarith [sq_nonneg (p.re * q.im - p.im * q.re)]

/-- The direction of angle `φ`. -/
def unitDir (φ : ℝ) : ℂ := ⟨cos φ, sin φ⟩

/-- A direction is a unit. -/
theorem norm_unitDir (φ : ℝ) : ‖unitDir φ‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply, unitDir]
  linear_combination sin_sq_add_cos_sq φ

/-- A translated point has a flat point pointing along the angle. -/
theorem le_planeDot_flat_slidPole {r : ℝ} (hr : |r - slideRadius| ≤ 23 / 1000) (φ : ℝ) :
    1 / 2 ≤ planeDot (flatOfPole (slidPole φ r)) (unitDir φ) := by
  obtain ⟨h1, h2⟩ := norm_slidPole_mem hr φ
  have hq1 : (1127 / 1000 : ℝ) ^ 2 ≤ ‖slidPole φ r‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hq2 : ‖slidPole φ r‖ ^ 2 ≤ (1173 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  set q := ‖slidPole φ r‖ ^ 2 with hq
  have hs : (534 / 1000 : ℝ) ≤ √(3 / (4 * q + 5)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  have hd : slideRadius - 23 / 1000 ≤ planeDot (slidPole φ r) (unitDir φ) := by
    have e : planeDot (slidPole φ r) (unitDir φ) =
        slideRadius + (r - slideRadius) * cos φ := by
      simp only [planeDot, slidPole, unitDir]
      linear_combination slideRadius * sin_sq_add_cos_sq φ
    have h3 : |(r - slideRadius) * cos φ| ≤ 23 / 1000 := by
      rw [abs_mul]
      calc |r - slideRadius| * |cos φ| ≤ 23 / 1000 * 1 :=
            mul_le_mul hr (Real.abs_cos_le_one φ) (abs_nonneg _) (by norm_num)
        _ = 23 / 1000 := by norm_num
    linarith [(abs_le.1 h3).1]
  have e : planeDot (flatOfPole (slidPole φ r)) (unitDir φ) =
      √(3 / (4 * q + 5)) / ‖slidPole φ r‖ * planeDot (slidPole φ r) (unitDir φ) := by
    simp only [planeDot, flatOfPole, Complex.smul_re, Complex.smul_im, smul_eq_mul, ← hq]
    ring
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  unfold slideRadius at hd
  nlinarith [mul_le_mul hs hd (by norm_num) (Real.sqrt_nonneg _)]

/-- **Translated points keep their order.**  Along a direction `e` of norm at most one that pairs
with the direction of twice the angle to at least `47/100`, a smaller offset has the larger flat
point. -/
theorem inner_flat_lt {r r' φ : ℝ} (hr : |r - slideRadius| ≤ 23 / 1000)
    (hr' : |r' - slideRadius| ≤ 23 / 1000) (hlt : r < r') {e : ℂ} (he : ‖e‖ ≤ 1)
    (h2 : 47 / 100 ≤ planeDot e (unitDir (2 * φ))) :
    planeDot (flatOfPole (slidPole φ r')) e < planeDot (flatOfPole (slidPole φ r)) e := by
  -- the pairing as a function of the offset and its derivative
  have hQ : ∀ t ∈ Set.Icc r r', |t - slideRadius| ≤ 23 / 1000 := fun t ht => by
    rw [abs_le] at hr hr' ⊢
    constructor <;> linarith [ht.1, ht.2]
  set Q : ℝ → ℝ := fun t => ‖slidPole φ t‖ ^ 2 * (4 * ‖slidPole φ t‖ ^ 2 + 5) with hQdef
  have hQpos : ∀ t ∈ Set.Icc r r', 0 < Q t := fun t ht => by
    have := (norm_slidPole_mem (hQ t ht) φ).1
    have : (0 : ℝ) < ‖slidPole φ t‖ := by linarith
    positivity
  set g : ℝ → ℝ := fun t => √3 * planeDot (slidPole φ t) e / √(Q t) with hg
  have hgeq : ∀ t ∈ Set.Icc r r', planeDot (flatOfPole (slidPole φ t)) e = g t := fun t ht => by
    have := (norm_slidPole_mem (hQ t ht) φ).1
    have h0 : (0 : ℝ) < ‖slidPole φ t‖ := by linarith
    simp only [hg, hQdef, planeDot, flatOfPole, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_sq h0.le]
    field_simp
  rw [← sub_pos, hgeq r (Set.left_mem_Icc.2 hlt.le), hgeq r' (Set.right_mem_Icc.2 hlt.le), sub_pos]
  have hder : ∀ t ∈ Set.Icc r r', HasDerivAt g
      (√3 / √(Q t) * (e.re - planeDot (slidPole φ t) e * (slidPole φ t).re *
        (8 * ‖slidPole φ t‖ ^ 2 + 5) / Q t)) t := fun t ht => by
    have hQ0 := hQpos t ht
    have d0 : ∀ x, slidPole φ x = ⟨slideRadius * cos φ + (x - slideRadius), slideRadius * sin φ⟩ :=
      fun x => rfl
    have dq : HasDerivAt (fun x => ‖slidPole φ x‖ ^ 2) (2 * (slidPole φ t).re) t := by
      simp only [norm_sq_slidPole]
      have h1 : HasDerivAt (fun x : ℝ => x - slideRadius) 1 t :=
        (hasDerivAt_id t).sub_const _
      have h := (((h1.pow 2).const_add (slideRadius ^ 2))).add
        ((h1.const_mul (2 * slideRadius)).mul_const (cos φ))
      refine h.congr_deriv ?_
      simp [slidPole]
      ring
    have dQ : HasDerivAt Q (2 * (slidPole φ t).re * (8 * ‖slidPole φ t‖ ^ 2 + 5)) t := by
      refine (dq.mul ((dq.const_mul 4).add_const 5)).congr_deriv ?_
      ring
    have dd : HasDerivAt (fun x => planeDot (slidPole φ x) e) e.re t := by
      simp only [planeDot, d0]
      refine ((((hasDerivAt_id t).sub_const slideRadius).const_add _).mul_const e.re
        |>.add_const _).congr_deriv ?_
      simp
    refine ((dd.const_mul √3).div (dQ.sqrt hQ0.ne') (Real.sqrt_ne_zero'.2 hQ0)).congr_deriv ?_
    field_simp
    rw [Real.sq_sqrt hQ0.le]
    ring
  refine strictAntiOn_of_deriv_neg (convex_Icc r r')
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt
  rw [interior_Icc] at ht
  have ht' : t ∈ Set.Icc r r' := ⟨ht.1.le, ht.2.le⟩
  rw [(hder t ht').deriv]
  refine mul_neg_of_pos_of_neg (div_pos (by positivity) (Real.sqrt_pos.2 (hQpos t ht'))) ?_
  -- twice the direction of the point against twice the angle
  obtain ⟨n1, n2⟩ := norm_slidPole_mem (hQ t ht') φ
  set y := slidPole φ t with hy
  set q := ‖y‖ ^ 2 with hq
  have hq0 : (127 / 100 : ℝ) ≤ q := by
    have := pow_le_pow_left₀ (by norm_num) n1 2
    norm_num at this
    linarith
  have hq1 : q ≤ 138 / 100 := by
    have := pow_le_pow_left₀ (norm_nonneg _) n2 2
    norm_num at this
    linarith
  have hqe : q = y.re ^ 2 + y.im ^ 2 := by
    rw [hq, Complex.sq_norm, Complex.normSq_apply]
    ring
  set w : ℂ := ⟨y.re ^ 2 - y.im ^ 2, 2 * (y.re * y.im)⟩ with hw
  set d := t - slideRadius with hd
  have hd2 := abs_le.1 (hQ t ht')
  rw [← hd] at hd2
  have hwd : planeDot e w ≥ slideRadius ^ 2 * (47 / 100) - 2 * slideRadius * |d| - d ^ 2 := by
    have e1 : planeDot e w = slideRadius ^ 2 * planeDot e (unitDir (2 * φ)) +
        2 * slideRadius * d * planeDot e (unitDir φ) + d ^ 2 * e.re := by
      simp only [hw, hy, slidPole, planeDot, unitDir, Real.cos_two_mul', Real.sin_two_mul, hd]
      ring
    have b1 : |planeDot e (unitDir φ)| ≤ 1 :=
      (abs_planeDot_le _ _).trans (by rw [norm_unitDir, mul_one]; exact he)
    have b2 : |e.re| ≤ 1 := (Complex.abs_re_le_norm e).trans he
    have c1 : -(2 * slideRadius * |d|) ≤ 2 * slideRadius * d * planeDot e (unitDir φ) := by
      refine (abs_le.1 ?_).1
      rw [abs_mul, abs_mul, abs_of_pos (by unfold slideRadius; norm_num : 0 < 2 * slideRadius)]
      exact mul_le_of_le_one_right (by unfold slideRadius; positivity) b1
    have c2 : -(d ^ 2) ≤ d ^ 2 * e.re := by nlinarith [(abs_le.1 b2).1, sq_nonneg d]
    have c3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg slideRadius)
    linarith
  have hw56 : 56 / 100 ≤ planeDot e w := by
    have habs : |d| ≤ 23 / 1000 := hQ t ht'
    unfold slideRadius at hwd
    nlinarith [abs_nonneg d, sq_abs d]
  have hQe : Q t = q * (4 * q + 5) := by simp only [hQdef, ← hy, ← hq]
  rw [hQe, sub_neg, lt_div_iff₀ (by positivity)]
  have hkey : planeDot y e * y.re = (planeDot e w + q * e.re) / 2 := by
    rw [hqe]
    simp only [planeDot, hw]
    ring
  have hre : |e.re| ≤ 1 := (Complex.abs_re_le_norm e).trans he
  rw [hkey]
  nlinarith [(abs_le.1 hre).1, (abs_le.1 hre).2,
    mul_le_mul_of_nonneg_right hw56 (by positivity : (0 : ℝ) ≤ 8 * q + 5)]

/-- The translation at a direction of the page. -/
def slideVec (ccw : Bool) (u : ℂ) : ℂ :=
  let ψ := slideAngle (1000 * u.re)
  let v : ℂ :=
    Real.smoothTransition (-2 * u.im) • (⟨slideRadius * (cos ψ - 1), slideRadius * sin ψ⟩ : ℂ)
  if ccw then v else conj v

/-- The translation is smooth. -/
theorem contDiff_slideVec (ccw : Bool) : ContDiff ℝ ∞ (slideVec ccw) := by
  have hψ : ContDiff ℝ ∞ fun u : ℂ => slideAngle (1000 * u.re) :=
    contDiff_slideAngle.comp (contDiff_const.mul Complex.reCLM.contDiff)
  have hv : ContDiff ℝ ∞ fun u : ℂ => Real.smoothTransition (-2 * u.im) •
      (⟨slideRadius * (cos (slideAngle (1000 * u.re)) - 1),
        slideRadius * sin (slideAngle (1000 * u.re))⟩ : ℂ) := by
    refine ContDiff.smul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul Complex.imCLM.contDiff)) ?_
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.mul ((Real.contDiff_cos.comp hψ).sub contDiff_const)).prodMk
        (contDiff_const.mul (Real.contDiff_sin.comp hψ)))
  cases ccw
  · exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hv
  · exact hv

/-- The translation is bounded. -/
theorem norm_slideVec_le (ccw : Bool) (u : ℂ) : ‖slideVec ccw u‖ ≤ 3 := by
  have key : ‖Real.smoothTransition (-2 * u.im) •
      (⟨slideRadius * (cos (slideAngle (1000 * u.re)) - 1),
        slideRadius * sin (slideAngle (1000 * u.re))⟩ : ℂ)‖ ≤ 3 := by
    set ψ := slideAngle (1000 * u.re)
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
    refine abs_le_of_sq_le_sq ?_ (by norm_num) |> fun h => (le_abs_self _).trans h
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold slideRadius
    nlinarith [sin_sq_add_cos_sq ψ, Real.neg_one_le_cos ψ]
  cases ccw
  · simpa [slideVec] using key
  · simpa [slideVec] using key

/-- The translation vanishes away from the middle of the pages. -/
theorem slideVec_eq_zero (ccw : Bool) {u : ℂ}
    (h : 251 / 1000000 ≤ |u.re| ∨ 0 ≤ u.im) : slideVec ccw u = 0 := by
  have key : Real.smoothTransition (-2 * u.im) •
      (⟨slideRadius * (cos (slideAngle (1000 * u.re)) - 1),
        slideRadius * sin (slideAngle (1000 * u.re))⟩ : ℂ) = 0 := by
    rcases h with h | h
    · rcases le_abs.1 h with h1 | h1
      · rw [slideAngle_of_ge (by linarith)]
        simp [Complex.ext_iff]
      · rw [slideAngle_of_le (by linarith)]
        simp [Complex.ext_iff]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  cases ccw
  · simp only [slideVec, Bool.false_eq_true, if_false]
    rw [key, map_zero]
  · simp only [slideVec, if_true]
    exact key

/-- On the middle pages the translation takes the chart points to the translated ones. -/
theorem add_slideVec_pageDir {τ : ℝ} (hτ : 1 / 2 ≤ cos τ) (r : ℝ) :
    (r : ℂ) + slideVec true (pageDir τ) = slidPole (slideAngle (1000 * sin τ)) r := by
  have h : Real.smoothTransition (-2 * (pageDir τ).im) = 1 :=
    Real.smoothTransition.one_of_one_le (by simp [pageDir]; linarith)
  simp only [slideVec, if_true]
  rw [h, one_smul]
  apply Complex.ext
  · simp [slidPole, pageDir]
    ring
  · simp [slidPole, pageDir]

end Kirby.DualHandles
