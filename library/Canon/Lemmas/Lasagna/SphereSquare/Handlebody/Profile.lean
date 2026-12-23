/-
Radial functions of the handlebody of the 0-framed Hopf link inside `S² × S²`.
-/
import Canon.Lemmas.Analysis.CornerRounding
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.ModelTube

/-!
# The radial functions

A point `(a, b)` of a handle is sent to a point with `|1/z| = farLength |a| |b|` and
`|w| = nearLength |a| |b|`.  Off the centre of the handle this is the collar map followed by
`(z, w) ↦ (e^{3|z|²} z, e^{3|w|²} w)`; near the centre the height of the collar is held fixed.
Along the rounded edge of the handle the product of the two lengths increases from `0` towards
`1`, so each complex ray at `(∞, ∞)` meets the edge once.

## Main definitions and results

* `Lasagna.SphereSquare.Handlebody.blend`, `Lasagna.SphereSquare.Handlebody.stretchLength`.
* `Lasagna.SphereSquare.Handlebody.edgeRatio` and
  `Lasagna.SphereSquare.Handlebody.exists_hasDerivAt_log_edgeRatio`.
* `Lasagna.SphereSquare.Handlebody.strictMonoOn_edgeRatio`,
  `Lasagna.SphereSquare.Handlebody.edgeRatio_lt_one`,
  `Lasagna.SphereSquare.Handlebody.exists_edgeRatio_eq`.
-/

open Set Filter Real CornerRounding
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The identity from `3/4` on, held at `3/5` below `3/5`. -/
def blend (x : ℝ) : ℝ := 3 / 5 + (x - 3 / 5) * smoothTransition (20 / 3 * (x - 3 / 5))

/-- The blended radius is smooth. -/
theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- The blended radius is `3/5` up to `3/5`. -/
theorem blend_eq_const {x : ℝ} (hx : x ≤ 3 / 5) : blend x = 3 / 5 := by
  rw [blend, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The blended radius is the radius from `3/4` on. -/
theorem blend_eq_self {x : ℝ} (hx : 3 / 4 ≤ x) : blend x = x := by
  rw [blend, smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

/-- The blended radius is at least `3/5`. -/
theorem le_blend (x : ℝ) : 3 / 5 ≤ blend x := by
  rcases le_or_gt x (3 / 5) with h | h
  · rw [blend_eq_const h]
  · rw [blend]
    nlinarith [smoothTransition.nonneg (20 / 3 * (x - 3 / 5))]

/-- The blended radius is at most the larger of `3/5` and the radius. -/
theorem blend_le (x : ℝ) : blend x ≤ max (3 / 5) x := by
  rcases le_or_gt x (3 / 5) with h | h
  · rw [blend_eq_const h]
    exact le_max_left _ _
  · rw [max_eq_right h.le, blend]
    nlinarith [smoothTransition.le_one (20 / 3 * (x - 3 / 5))]

/-- The blended radius has a derivative that is not negative. -/
theorem deriv_blend_nonneg (x : ℝ) : 0 ≤ deriv blend x := by
  set v := 20 / 3 * (x - 3 / 5) with hv
  have h1 : HasDerivAt (fun y : ℝ => 20 / 3 * (y - 3 / 5)) (20 / 3) x := by
    simpa using ((hasDerivAt_id x).sub_const (3 / 5)).const_mul (20 / 3 : ℝ)
  have h2 := ((((hasDerivAt_id x).sub_const (3 / 5)).mul
    (((smoothTransition.contDiff (n := 1)).differentiable (by simp) v).hasDerivAt.comp x h1))
    |>.const_add (3 / 5))
  rw [show deriv blend x = _ from h2.deriv]
  have h0 : 0 ≤ deriv smoothTransition v := smoothTransition.monotone.deriv_nonneg
  have hs : 0 ≤ smoothTransition v := smoothTransition.nonneg _
  rcases le_or_gt x (3 / 5) with h | h
  · rw [deriv_smoothTransition_of_nonpos (by rw [hv]; linarith)]
    simpa using hs
  · simp only [id_eq, Function.comp_apply, one_mul]
    exact add_nonneg hs (mul_nonneg (by linarith) (mul_nonneg h0 (by norm_num)))

/-- The blended radius is monotone. -/
theorem monotone_blend : Monotone blend :=
  monotone_of_deriv_nonneg (contDiff_blend.differentiable (by simp)) deriv_blend_nonneg

/-- The length of the stretched point of length `r`. -/
def stretchLength (r : ℝ) : ℝ := r * exp (3 * r ^ 2)

/-- Stretching is smooth. -/
theorem contDiff_stretchLength : ContDiff ℝ ∞ stretchLength :=
  contDiff_id.mul (contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))

/-- A positive length stays positive. -/
theorem stretchLength_pos {r : ℝ} (hr : 0 < r) : 0 < stretchLength r := mul_pos hr (exp_pos _)

/-- Stretching increases strictly on the lengths. -/
theorem strictMonoOn_stretchLength : StrictMonoOn stretchLength (Ici 0) := by
  intro a ha b _ hab
  exact mul_lt_mul'' hab (exp_lt_exp.2 (by nlinarith [show (0 : ℝ) ≤ a from ha])) ha (exp_pos _).le

/-- The square of the first width. -/
theorem widthFst_sq {N : ℝ} (hN : 0 ≤ N) : widthFst N ^ 2 = (1 + N) / (1 + 2 * N) :=
  sq_sqrt (by positivity)

/-- The square of the second width. -/
theorem widthSnd_sq {N : ℝ} (hN : 0 ≤ N) : widthSnd N ^ 2 = (1 + 2 * N)⁻¹ := by
  rw [widthSnd, inv_pow, sq_sqrt (by positivity)]

/-- The bound that makes the far length increase with the radius. -/
theorem inv_lt_heightBound {k N : ℝ} (h1 : 3 / 5 ≤ k) (h2 : k ≤ 5 / 4) (hN : 0 ≤ N) :
    k⁻¹ < (2 - k)⁻¹ + 6 * (2 - k) * ((1 + N) / (1 + 2 * N)) := by
  have hM : 1 / 2 ≤ (1 + N) / (1 + 2 * N) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hk : k⁻¹ ≤ 5 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hs : 0 < (2 - k)⁻¹ := inv_pos.2 (by linarith)
  nlinarith

/-- The length of `1/z` at the point of the handle with the radii `x`, `y`. -/
def farLength (x y : ℝ) : ℝ :=
  x * (blend x * stretchLength ((2 - blend x) * widthFst (y ^ 2)))⁻¹

/-- The length of `w` at the point of the handle with the radii `x`, `y`. -/
def nearLength (x y : ℝ) : ℝ := stretchLength ((2 - blend x) * (widthSnd (y ^ 2) * y))

/-- The product of the two lengths in closed form. -/
theorem farLength_mul_nearLength {x y : ℝ} (hx : blend x < 2) :
    farLength x y * nearLength x y =
      x / blend x * (y * (√(1 + y ^ 2))⁻¹) * exp (-(3 * (2 - blend x) ^ 2) / (1 + 2 * y ^ 2)) := by
  have hs : 0 < 2 - blend x := by linarith
  have hb : 0 < blend x := lt_of_lt_of_le (by norm_num) (le_blend x)
  have hw := widthFst_pos (sq_nonneg y)
  have hq : widthSnd (y ^ 2) = widthFst (y ^ 2) * (√(1 + y ^ 2))⁻¹ := by
    rw [widthFst, widthSnd, sqrt_div (by positivity)]
    field_simp
  rw [farLength, nearLength, stretchLength, stretchLength, mul_pow (2 - blend x),
    mul_pow (2 - blend x), widthFst_sq (sq_nonneg y), mul_pow (widthSnd (y ^ 2)),
    widthSnd_sq (sq_nonneg y), hq]
  rw [show -(3 * (2 - blend x) ^ 2) / (1 + 2 * y ^ 2) =
      3 * ((2 - blend x) ^ 2 * ((1 + 2 * y ^ 2)⁻¹ * y ^ 2)) -
        3 * ((2 - blend x) ^ 2 * ((1 + y ^ 2) / (1 + 2 * y ^ 2))) by field_simp; ring, exp_sub]
  field_simp

/-- The first radius of the rounded edge. -/
def edgeX (u : ℝ) : ℝ := (2 + u - profile u) / 2

/-- The second radius of the rounded edge. -/
def edgeY (u : ℝ) : ℝ := (2 + u + profile u) / 2

/-- The first radius of the edge is smooth. -/
theorem contDiff_edgeX : ContDiff ℝ ∞ edgeX :=
  ((contDiff_const.add contDiff_id).sub contDiff_profile).div_const 2

/-- The second radius of the edge is smooth. -/
theorem contDiff_edgeY : ContDiff ℝ ∞ edgeY :=
  ((contDiff_const.add contDiff_id).add contDiff_profile).div_const 2

/-- Before the corner the edge has the second radius `1`. -/
theorem edge_of_le {u : ℝ} (hu : u ≤ -(3 / 2000)) : edgeX u = 1 + u ∧ edgeY u = 1 := by
  have h : profile u = -u := by
    rw [profile_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith)]
  constructor <;> simp only [edgeX, edgeY, h] <;> ring

/-- After the corner the edge has the first radius `1`. -/
theorem edge_of_ge {u : ℝ} (hu : 3 / 2000 ≤ u) : edgeX u = 1 ∧ edgeY u = 1 + u := by
  have h : profile u = u := by
    rw [profile_eq_abs (by rwa [abs_of_nonneg (by linarith)]), abs_of_nonneg (by linarith)]
  constructor <;> simp only [edgeX, edgeY, h] <;> ring

/-- The profile is not negative. -/
theorem profile_nonneg (u : ℝ) : 0 ≤ profile u :=
  mul_nonneg (sub_nonneg.2 (window_le_one _)) (abs_nonneg _)

/-- Near the corner both radii are near `1`. -/
theorem edge_near {u : ℝ} (hu : |u| ≤ 3 / 2000) :
    |edgeX u - 1| ≤ 3 / 2000 ∧ |edgeY u - 1| ≤ 3 / 2000 := by
  have h1 := profile_nonneg u
  have h2 := profile_le_abs u
  rw [abs_le] at hu
  rw [edgeX, edgeY, abs_le, abs_le]
  have h3 : |u| ≤ 3 / 2000 := abs_le.2 hu
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hu.1, hu.2]

/-- The bounds on the edge right of its start. -/
theorem edge_bounds {u : ℝ} (hu : -1 ≤ u) :
    0 ≤ edgeX u ∧ edgeX u ≤ 1001 / 1000 ∧ 0 < edgeY u ∧ (-1 < u → 0 < edgeX u) := by
  rcases le_or_gt u (-(3 / 2000)) with h | h
  · obtain ⟨e1, e2⟩ := edge_of_le h
    rw [e1, e2]
    exact ⟨by linarith, by linarith, one_pos, fun _ => by linarith⟩
  rcases le_or_gt (3 / 2000) u with h' | h'
  · obtain ⟨e1, e2⟩ := edge_of_ge h'
    rw [e1, e2]
    exact ⟨zero_le_one, by norm_num, by linarith, fun _ => one_pos⟩
  have h1 := profile_nonneg u
  have h2 := profile_le_abs u
  have h3 : |u| < 3 / 2000 := abs_lt.2 ⟨h, h'⟩
  have h4 : profile u + u ≤ 3 / 1000 := by linarith [le_abs_self u]
  rw [edgeX, edgeY]
  refine ⟨by linarith, ?_, by linarith [neg_abs_le u], fun _ => by linarith⟩
  rcases le_or_gt 0 u with h5 | h5 <;> linarith

/-- The height of the collar stays positive on the edge. -/
theorem blend_edgeX_le {u : ℝ} (hu : -1 ≤ u) : blend (edgeX u) ≤ 1001 / 1000 :=
  (blend_le _).trans (max_le (by norm_num) (edge_bounds hu).2.1)

/-- The product of the two lengths along the rounded edge. -/
def edgeRatio (u : ℝ) : ℝ := farLength (edgeX u) (edgeY u) * nearLength (edgeX u) (edgeY u)

/-- The closed form of the product along the edge. -/
theorem edgeRatio_eq {u : ℝ} (hu : -1 ≤ u) :
    edgeRatio u = edgeX u / blend (edgeX u) * (edgeY u * (√(1 + edgeY u ^ 2))⁻¹) *
      exp (-(3 * (2 - blend (edgeX u)) ^ 2) / (1 + 2 * edgeY u ^ 2)) :=
  farLength_mul_nearLength (by linarith [blend_edgeX_le hu])

/-- The product is positive right of the start of the edge. -/
theorem edgeRatio_pos {u : ℝ} (hu : -1 < u) : 0 < edgeRatio u := by
  rw [edgeRatio_eq hu.le]
  obtain ⟨-, -, hy, hx⟩ := edge_bounds hu.le
  have := hx hu
  have : 0 < blend (edgeX u) := lt_of_lt_of_le (by norm_num) (le_blend _)
  positivity

/-- At the start of the edge the product vanishes. -/
theorem edgeRatio_neg_one : edgeRatio (-1) = 0 := by
  obtain ⟨e1, -⟩ := edge_of_le (show (-1 : ℝ) ≤ -(3 / 2000) by norm_num)
  rw [edgeRatio_eq le_rfl, e1]
  simp

/-- The derivative of the profile is at most `10`. -/
theorem abs_deriv_profile_le {u : ℝ} (hu : |u| ≤ 3 / 2000) : |deriv profile u| ≤ 10 := by
  rcases eq_or_ne u 0 with rfl | hu0
  · have h : profile =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1 / 1000) (by norm_num)] with v hv
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
      rw [profile, horWindow, window_eq_one (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith),
        sub_self, zero_mul]
    rw [h.deriv_eq, deriv_const]
    norm_num
  · have hw : HasDerivAt horWindow (deriv window (1000 * u) * 1000) u := by
      have h1 : HasDerivAt (fun x : ℝ => 1000 * x) 1000 u := by
        simpa using (hasDerivAt_id u).const_mul (1000 : ℝ)
      exact (hasDerivAt_window _).differentiableAt.hasDerivAt.comp u h1
    rw [show deriv profile u = _ from ((hw.const_sub 1).mul (hasDerivAt_abs hu0)).deriv]
    have h2 : abs (deriv window (1000 * u) * 1000 * |u|) ≤ 6 * 1000 * (3 / 2000) := by
      rw [abs_mul, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_deriv_window_le _) (by norm_num)) hu
        (abs_nonneg _) (by norm_num)
    have h3 : |(1 - horWindow u) * (SignType.sign u : ℝ)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - horWindow u from sub_nonneg.2 (window_le_one _))]
      have h4 : |(SignType.sign u : ℝ)| ≤ 1 := by
        rcases lt_or_gt_of_ne hu0 with h | h <;> simp [h]
      exact mul_le_one₀ (sub_le_self _ (window_nonneg _)) (abs_nonneg _) h4
    refine (abs_add_le _ _).trans ?_
    rw [neg_mul, abs_neg]
    linarith

/-- The logarithm of the product as a function of the two radii. -/
def logRatio (x y : ℝ) : ℝ :=
  log x - log (blend x) + (log y - log (1 + y ^ 2) / 2) -
    3 * (2 - blend x) ^ 2 / (1 + 2 * y ^ 2)

/-- The product is the exponential of `logRatio`. -/
theorem edgeRatio_eq_exp {u : ℝ} (hu : -1 < u) :
    edgeRatio u = exp (logRatio (edgeX u) (edgeY u)) := by
  obtain ⟨-, -, hy, hx⟩ := edge_bounds hu.le
  have hb : 0 < blend (edgeX u) := lt_of_lt_of_le (by norm_num) (le_blend _)
  rw [edgeRatio_eq hu.le, logRatio, exp_sub, exp_add, exp_sub, exp_sub, exp_log (hx hu), exp_log hb,
    exp_log hy, ← log_sqrt (by positivity), exp_log (sqrt_pos.2 (by positivity)), neg_div,
    exp_neg]
  ring

/-- Near the corner the slope along the edge is positive whatever the slope of the profile. -/
theorem cornerSlope_pos {x y p : ℝ} (hxn : |x - 1| ≤ 3 / 2000) (hyn : |y - 1| ≤ 3 / 2000)
    (hp0 : -10 ≤ p) (hp1 : p ≤ 10) :
    0 < (1 - p) / 2 * (6 * (2 - x) / (1 + 2 * y ^ 2)) + (1 + p) / 2 *
      (y⁻¹ - y / (1 + y ^ 2) + 12 * (2 - x) ^ 2 * y / (1 + 2 * y ^ 2) ^ 2) := by
  rw [abs_le] at hxn hyn
  obtain ⟨hx0, hx1⟩ := hxn
  obtain ⟨hy0, hy1⟩ := hyn
  have hy2a : 2.99 ≤ 1 + 2 * y ^ 2 := by nlinarith
  have hy2b : 1 + 2 * y ^ 2 ≤ 3.01 := by nlinarith
  set Kx := 6 * (2 - x) / (1 + 2 * y ^ 2) with hKx
  have hKx1 : 1.98 ≤ Kx ∧ Kx ≤ 2.02 := by
    rw [hKx, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith
  have e1 : y⁻¹ - y / (1 + y ^ 2) = (y * (1 + y ^ 2))⁻¹ := by
    have : y ≠ 0 := by linarith
    field_simp
    ring
  have a1 : 1.98 ≤ y * (1 + y ^ 2) ∧ y * (1 + y ^ 2) ≤ 2.02 := by
    constructor <;> nlinarith
  have b1 : 0.49 ≤ (y * (1 + y ^ 2))⁻¹ ∧ (y * (1 + y ^ 2))⁻¹ ≤ 0.51 := by
    rw [le_inv_comm₀ (by norm_num) (by linarith [a1.1]),
      inv_le_comm₀ (by linarith [a1.1]) (by norm_num)]
    exact ⟨by linarith [a1.2], by linarith [a1.1]⟩
  have c1 : 0.996 ≤ (2 - x) ^ 2 ∧ (2 - x) ^ 2 ≤ 1.004 := by constructor <;> nlinarith
  have c2 : 0.994 ≤ (2 - x) ^ 2 * y ∧ (2 - x) ^ 2 * y ≤ 1.006 := by
    constructor <;> nlinarith [c1.1, c1.2]
  have c3 : 8.94 ≤ (1 + 2 * y ^ 2) ^ 2 ∧ (1 + 2 * y ^ 2) ^ 2 ≤ 9.0601 := by
    constructor <;> nlinarith
  have b2 : 1.3 ≤ 12 * (2 - x) ^ 2 * y / (1 + 2 * y ^ 2) ^ 2 ∧
      12 * (2 - x) ^ 2 * y / (1 + 2 * y ^ 2) ^ 2 ≤ 1.37 := by
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith [c2.1, c2.2, c3.1, c3.2]
  rw [e1]
  set Ky := (y * (1 + y ^ 2))⁻¹ + 12 * (2 - x) ^ 2 * y / (1 + 2 * y ^ 2) ^ 2 with hKy
  have hKy1 : 1.79 ≤ Ky ∧ Ky ≤ 1.88 := by
    rw [hKy]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  nlinarith [hKx1.1, hKx1.2, hKy1.1, hKy1.2]

/-- **Along the edge the logarithm of the product has positive derivative.** -/
theorem exists_hasDerivAt_log_edgeRatio {u : ℝ} (hu : -1 < u) :
    ∃ d, 0 < d ∧ HasDerivAt (fun v => logRatio (edgeX v) (edgeY v)) d u := by
  obtain ⟨-, hxle, hy, hxpos⟩ := edge_bounds hu.le
  have hx := hxpos hu
  have hb : 3 / 5 ≤ blend (edgeX u) := le_blend _
  have hble := blend_edgeX_le hu.le
  set x := edgeX u with hxdef
  set y := edgeY u with hydef
  set p := deriv profile u with hp
  have hdp : HasDerivAt profile p u :=
    (contDiff_profile.differentiable (by simp) u).hasDerivAt
  have hdx : HasDerivAt edgeX ((1 - p) / 2) u :=
    ((((hasDerivAt_id u).const_add 2).sub hdp).div_const 2)
  have hdy : HasDerivAt edgeY ((1 + p) / 2) u :=
    ((((hasDerivAt_id u).const_add 2).add hdp).div_const 2)
  set b := blend x with hbdef
  set db := deriv blend x with hdb
  have hdb0 : 0 ≤ db := deriv_blend_nonneg x
  have hblend : HasDerivAt blend db x := (contDiff_blend.differentiable (by simp) x).hasDerivAt
  have hdblend : HasDerivAt (fun v => blend (edgeX v)) (db * ((1 - p) / 2)) u :=
    HasDerivAt.comp (h₂ := blend) u hblend hdx
  set Kx := x⁻¹ - db / b + 6 * (2 - b) * db / (1 + 2 * y ^ 2) with hKx
  set Ky := y⁻¹ - y / (1 + y ^ 2) + 12 * (2 - b) ^ 2 * y / (1 + 2 * y ^ 2) ^ 2 with hKy
  refine ⟨(1 - p) / 2 * Kx + (1 + p) / 2 * Ky, ?_, ?_⟩
  · have hKy0 : 0 < Ky := by
      have h1 : 0 < y⁻¹ - y / (1 + y ^ 2) := by
        rw [show y⁻¹ - y / (1 + y ^ 2) = (y * (1 + y ^ 2))⁻¹ by field_simp; ring]
        positivity
      have h2 : 0 ≤ 12 * (2 - b) ^ 2 * y / (1 + 2 * y ^ 2) ^ 2 := by positivity
      linarith
    rcases lt_or_ge u (-(3 / 2000)) with h | h
    · have hev : profile =ᶠ[𝓝 u] fun v => -v := by
        filter_upwards [Iio_mem_nhds h] with v hv
        have hv' : v < -(3 / 2000) := hv
        rw [profile_eq_abs (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
      have hp1 : p = -1 := by rw [hp, hev.deriv_eq, deriv_neg]
      obtain ⟨e1, e2⟩ := edge_of_le h.le
      have hy1 : y = 1 := e2
      have hx1 : x < 1 := by rw [hxdef, e1]; linarith
      have hb1 : b ≤ 1 := (blend_le x).trans (max_le (by norm_num) hx1.le)
      have hkey : 0 ≤ 6 * (2 - b) / (1 + 2 * y ^ 2) - b⁻¹ := by
        rw [hy1]
        have : b⁻¹ ≤ 5 / 3 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        norm_num
        linarith
      have hKx0 : 0 < Kx := by
        rw [show Kx = x⁻¹ + db * (6 * (2 - b) / (1 + 2 * y ^ 2) - b⁻¹) by rw [hKx]; ring]
        exact add_pos_of_pos_of_nonneg (inv_pos.2 hx) (mul_nonneg hdb0 hkey)
      rw [hp1]
      linarith
    rcases le_or_gt u (3 / 2000) with h' | h'
    all_goals
      have hx34 : 3 / 4 < x := by
        rcases le_or_gt u (3 / 2000) with g | g
        · have := (abs_le.1 (edge_near (abs_le.2 ⟨by linarith, g⟩)).1).1
          linarith
        · rw [hxdef, (edge_of_ge g.le).1]; norm_num
      have hbx : b = x := blend_eq_self hx34.le
      have hdb1 : db = 1 := by
        have hev : blend =ᶠ[𝓝 x] id := by
          filter_upwards [Ioi_mem_nhds hx34] with v hv
          exact blend_eq_self (le_of_lt hv)
        rw [hdb, hev.deriv_eq, deriv_id]
      have hKx' : Kx = 6 * (2 - x) / (1 + 2 * y ^ 2) := by
        rw [hKx, hbx, hdb1, one_div]
        ring
    · have hu3 : |u| ≤ 3 / 2000 := abs_le.2 ⟨by linarith, h'⟩
      obtain ⟨hxn, hyn⟩ := edge_near hu3
      have hp10 := abs_le.1 (abs_deriv_profile_le hu3)
      rw [← hp] at hp10
      rw [hKx', hKy, hbx]
      exact cornerSlope_pos hxn hyn hp10.1 hp10.2
    · have hev : profile =ᶠ[𝓝 u] id := by
        filter_upwards [Ioi_mem_nhds h'] with v hv
        have hv' : 3 / 2000 < v := hv
        rw [profile_eq_abs (by rw [abs_of_pos (by linarith)]; linarith),
          abs_of_pos (by linarith)]
        rfl
      have hp1 : p = 1 := by rw [hp, hev.deriv_eq, deriv_id]
      rw [hp1]
      linarith
  · have hlogx : HasDerivAt (fun v => log (edgeX v)) (((1 - p) / 2) / x) u := hdx.log hx.ne'
    have hlogb : HasDerivAt (fun v => log (blend (edgeX v))) (db * ((1 - p) / 2) / b) u :=
      hdblend.log (by linarith)
    have hlogy : HasDerivAt (fun v => log (edgeY v)) (((1 + p) / 2) / y) u := hdy.log hy.ne'
    have hlog1 : HasDerivAt (fun v => log (1 + edgeY v ^ 2))
        ((2 * y * ((1 + p) / 2)) / (1 + y ^ 2)) u := by
      have := ((hdy.pow 2).const_add 1).log (show (1 + edgeY u ^ 2 : ℝ) ≠ 0 by positivity)
      simpa using this
    have hnum : HasDerivAt (fun v => 3 * (2 - blend (edgeX v)) ^ 2)
        (3 * (2 * (2 - b) * -(db * ((1 - p) / 2)))) u := by
      simpa using ((hdblend.const_sub 2).pow 2).const_mul (3 : ℝ)
    have hden : HasDerivAt (fun v => 1 + 2 * edgeY v ^ 2) (2 * (2 * y * ((1 + p) / 2))) u := by
      simpa using ((hdy.pow 2).const_mul (2 : ℝ)).const_add 1
    refine (((hlogx.sub hlogb).add (hlogy.sub (hlog1.div_const 2))).sub
      (hnum.div hden (show (1 + 2 * edgeY u ^ 2 : ℝ) ≠ 0 by positivity))).congr_deriv ?_
    have hb' : b ≠ 0 := by linarith
    rw [hKx, hKy]
    field_simp
    ring

/-- **The product increases strictly along the edge.** -/
theorem strictMonoOn_edgeRatio : StrictMonoOn edgeRatio (Ici (-1)) := by
  have hlog : StrictMonoOn (fun v => logRatio (edgeX v) (edgeY v)) (Ioi (-1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨d, -, hd⟩ := exists_hasDerivAt_log_edgeRatio hv
      exact hd.continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hv
      obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_log_edgeRatio hv
      rwa [hd.deriv]
  intro a ha b _ hab
  have hb : -1 < b := lt_of_le_of_lt ha hab
  rcases (show (-1 : ℝ) ≤ a from ha).eq_or_lt with h | h
  · rw [← h, edgeRatio_neg_one]
    exact edgeRatio_pos hb
  · rw [edgeRatio_eq_exp h, edgeRatio_eq_exp hb]
    exact exp_lt_exp.2 (hlog h hb hab)

/-- After the corner the product in terms of the second radius. -/
theorem edgeRatio_of_ge {u : ℝ} (hu : 3 / 2000 ≤ u) :
    edgeRatio u = (1 + u) * (√(1 + (1 + u) ^ 2))⁻¹ * exp (-3 / (1 + 2 * (1 + u) ^ 2)) := by
  obtain ⟨e1, e2⟩ := edge_of_ge hu
  rw [edgeRatio_eq (by linarith), e1, e2, blend_eq_self (by norm_num)]
  norm_num

/-- The product stays below `1`. -/
theorem edgeRatio_lt_one {u : ℝ} (hu : -1 ≤ u) : edgeRatio u < 1 := by
  have key : ∀ v : ℝ, 3 / 2000 ≤ v → edgeRatio v < 1 := by
    intro v hv
    rw [edgeRatio_of_ge hv]
    have h1 : (1 + v) * (√(1 + (1 + v) ^ 2))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      exact lt_sqrt_of_sq_lt (by linarith)
    have h2 : exp (-3 / (1 + 2 * (1 + v) ^ 2)) ≤ 1 :=
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have h3 : (0 : ℝ) ≤ (1 + v) * (√(1 + (1 + v) ^ 2))⁻¹ :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [exp_pos (-3 / (1 + 2 * (1 + v) ^ 2))]
  rcases le_or_gt (3 / 2000) u with h | h
  · exact key u h
  · exact (strictMonoOn_edgeRatio hu (show (-1 : ℝ) ≤ 1 by norm_num) (by linarith)).trans
      (key 1 (by norm_num))

/-- The product is continuous along the edge. -/
theorem continuousOn_edgeRatio : ContinuousOn edgeRatio (Ici (-1)) := by
  refine ContinuousOn.congr ?_ fun u hu => edgeRatio_eq hu
  have hx := contDiff_edgeX.continuous
  have hy := contDiff_edgeY.continuous
  have hb := contDiff_blend.continuous.comp hx
  refine ((Continuous.mul (Continuous.div hx hb fun v => ?_) (hy.mul ?_)).mul ?_).continuousOn
  · exact (lt_of_lt_of_le (by norm_num) (le_blend _)).ne'
  · exact (continuous_sqrt.comp ((continuous_const (y := (1 : ℝ))).add (hy.pow 2))).inv₀ fun v =>
      (sqrt_pos.2 (show (0 : ℝ) < 1 + edgeY v ^ 2 by positivity)).ne'
  · exact continuous_exp.comp ((((continuous_const.mul
      ((continuous_const.sub hb).pow 2)).neg).div
      ((continuous_const (y := (1 : ℝ))).add ((continuous_const (y := (2 : ℝ))).mul (hy.pow 2))))
        fun v => show (1 + 2 * edgeY v ^ 2 : ℝ) ≠ 0 by positivity)

/-- Every number of `[0, 1)` is the product at some point of the edge. -/
theorem exists_edgeRatio_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ u, -1 ≤ u ∧ edgeRatio u = t := by
  set v : ℝ := 12 / (1 - t) with hv
  have hpos : 0 < 1 - t := by linarith
  have hv12 : 12 ≤ v := by
    rw [hv, le_div_iff₀ hpos]
    linarith
  have hlow : t ≤ edgeRatio v := by
    rw [edgeRatio_of_ge (by linarith)]
    have hy : 0 < 1 + v := by linarith
    have a1 : 1 - 1 / (1 + v) ≤ (1 + v) * (√(1 + (1 + v) ^ 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hs : √(1 + (1 + v) ^ 2) ≤ 1 + v + 1 := (sqrt_le_left (by linarith)).2 (by nlinarith)
      have h0' : 0 ≤ 1 - 1 / (1 + v) := by
        rw [sub_nonneg, div_le_one hy]
        linarith
      calc (1 - 1 / (1 + v)) * √(1 + (1 + v) ^ 2) ≤ (1 - 1 / (1 + v)) * (1 + v + 1) :=
            mul_le_mul_of_nonneg_left hs h0'
        _ ≤ 1 + v := by
          rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add,
            ← sub_le_iff_le_add', le_div_iff₀ hy]
          linarith
    have a2 : 1 - 3 / (1 + v) ≤ exp (-3 / (1 + 2 * (1 + v) ^ 2)) := by
      refine le_trans ?_ (add_one_le_exp _)
      rw [neg_div]
      have : 3 / (1 + 2 * (1 + v) ^ 2) ≤ 3 / (1 + v) :=
        div_le_div_of_nonneg_left (by norm_num) hy (by nlinarith)
      linarith
    have a3 : 4 / (1 + v) ≤ 1 - t := by
      rw [div_le_iff₀ hy, hv]
      field_simp
      nlinarith
    have a4 : 0 ≤ 1 - 3 / (1 + v) := by
      rw [sub_nonneg, div_le_one hy]
      linarith
    have a5 := mul_le_mul a1 a2 a4 (mul_nonneg hy.le (by positivity))
    have a6 : 0 ≤ 1 / (1 + v) * (3 / (1 + v)) := by positivity
    nlinarith [a3, a5, a6, show 4 / (1 + v) = 1 / (1 + v) + 3 / (1 + v) by ring]
  obtain ⟨u, hu, hut⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ v by linarith)
    (continuousOn_edgeRatio.mono Icc_subset_Ici_self)
    (show t ∈ Icc (edgeRatio (-1)) (edgeRatio v) from ⟨by rwa [edgeRatio_neg_one], hlow⟩)
  exact ⟨u, hu.1, hut⟩

end Lasagna.SphereSquare.Handlebody
