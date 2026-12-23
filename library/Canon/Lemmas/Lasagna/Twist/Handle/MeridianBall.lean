/-
The ball around a meridian of the torus, seen on the handle.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.Angles
import Canon.Lemmas.Lasagna.Twist.Handle.BallOfInverse
import Canon.Lemmas.Lasagna.Twist.Handle.MeridianShape
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The ball around a meridian

The coordinate `x₀` runs along the torus near the meridian over `y₁ = 0`, `y₀ < 0`, and the
coordinates `x₁, x₂` give the meridian radially.  So the unit ball meets the handle in the set
`x₃ = 0`, `x₁² + x₂² = bandSq x₀`, which is a cone near the unit sphere.

## Main definitions and results

* `Lasagna.StandardHandle.bandSq`: the profile.
* `Lasagna.StandardHandle.exists_meridianBall`: the ball and how it meets the handle.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna.StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The square of the radius of the band at the coordinate `t`. -/
def bandSq (t : ℝ) : ℝ :=
  9 / 16 * (t ^ 2 + 1 / 50 * (1 - Real.smoothTransition ((t ^ 2 - 3 / 10) / (1 / 10))))

theorem bandSq_pos (t : ℝ) : 0 < bandSq t := by
  refine mul_pos (by norm_num) ?_
  rcases le_or_gt (t ^ 2) (3 / 10) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by norm_num))]
    positivity
  · have := Real.smoothTransition.le_one ((t ^ 2 - 3 / 10) / (1 / 10))
    nlinarith

theorem bandSq_bounds (t : ℝ) : 9 / 16 * t ^ 2 ≤ bandSq t ∧ bandSq t ≤ 9 / 16 * (t ^ 2 + 1 / 50) := by
  have h1 := Real.smoothTransition.le_one ((t ^ 2 - 3 / 10) / (1 / 10))
  have h0 := Real.smoothTransition.nonneg ((t ^ 2 - 3 / 10) / (1 / 10))
  constructor <;> unfold bandSq <;> nlinarith

/-- Far from the middle the band is a cone. -/
theorem bandSq_of_le {t : ℝ} (h : 2 / 5 ≤ t ^ 2) : bandSq t = 9 / 16 * t ^ 2 := by
  rw [bandSq, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))]
  ring

theorem contDiff_bandSq : ContDiff ℝ ∞ bandSq :=
  contDiff_const.mul ((contDiff_id.pow 2).add (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)))))

/-- The coordinates across the band. -/
def across (x : E4) : ℂ := ⟨x 1, x 2⟩

theorem contDiff_across : ContDiff ℝ ∞ across :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_coord 1).prodMk (contDiff_coord 2))

theorem norm_across_sq (x : E4) : ‖across x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [across, sq]

/-- The coordinates across, scaled to the circle of radius `1/20` on the band. -/
def scaled (x : E4) : ℂ := (1 / 10 / √(bandSq (x 0) + 3 * ‖across x‖ ^ 2)) • across x

theorem norm_scaled_sq (x : E4) :
    ‖scaled x‖ ^ 2 = ‖across x‖ ^ 2 / (100 * (bandSq (x 0) + 3 * ‖across x‖ ^ 2)) := by
  have hp : 0 < bandSq (x 0) + 3 * ‖across x‖ ^ 2 := by
    have := bandSq_pos (x 0); positivity
  rw [scaled, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hp.le]
  field_simp
  ring

theorem norm_scaled_lt (x : E4) : 300 * ‖scaled x‖ ^ 2 < 1 := by
  have := bandSq_pos (x 0)
  rw [norm_scaled_sq, ← mul_div_assoc, div_lt_one (by positivity)]
  nlinarith [sq_nonneg ‖across x‖]

theorem norm_scaled_eq_iff (x : E4) :
    ‖scaled x‖ = 1 / 20 ↔ x 1 ^ 2 + x 2 ^ 2 = bandSq (x 0) := by
  have := bandSq_pos (x 0)
  rw [← norm_across_sq, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_scaled_sq,
    div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem contDiff_scaled : ContDiff ℝ ∞ scaled :=
  ((contDiff_const.div (((contDiff_bandSq.comp (contDiff_coord 0)).add
    (contDiff_const.mul (contDiff_across.norm_sq ℝ))).sqrt fun x => by
      have := bandSq_pos (x 0); positivity) fun x => by
      have := bandSq_pos (x 0); positivity)).smul contDiff_across

/-- The coordinate along the band of a point of the torus. -/
def alongTorus (y : E4) : ℝ := -(4 * y 1) / √(radial y)

/-- **The ball around a meridian**, with a reflection in `x₃` if needed. -/
theorem exists_meridianBall : ∃ (Y : E4 → E4) (S : E4 →L[ℝ] E4)
    (b : Ball (Manifold.Orientation.euclidean 4)),
      (S = ContinuousLinearMap.id ℝ E4 ∨ S = flipCoord 3) ∧ (∀ x, b.toFun x = invert (Y (S x))) ∧
      b.image ⊆ Metric.ball 0 (1 / 10) ∧
      (∀ y ∈ torusSet, y 0 < 0 → |alongTorus y| < 4 / 5 →
        ∃ x : E4, ‖x‖ < 1 ∧ x 3 = 0 ∧ Y x = y) ∧
      (∀ x, |x 0| < 2 → ContDiffAt ℝ ∞ Y x ∧ Y x 3 = x 3 ∧ Y x ≠ spot ∧ alongTorus (Y x) = x 0 ∧
        (invert (Y x) ∈ carrier ↔ x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = bandSq (x 0)) ∧
        (horiz (Y x)).re < 0 ∧ ∃ c : ℝ, 0 < c ∧ merid (Y x) = c • across x) := by
  obtain ⟨Θ, Θ', hΘ, hΘ', hinv, hinv', hray, hsmall, hon⟩ := exists_meridianShape
  let p : E4 → ℂ := fun x => (4 : ℝ) • Θ (scaled x)
  let Y : E4 → E4 := fun x =>
    !₂[-(√(4 + (p x).re) * √(1 - (x 0 / 4) ^ 2)), -(√(4 + (p x).re) * (x 0 / 4)), (p x).im, x 3]
  have hp : ContDiff ℝ ∞ p := (hΘ.comp contDiff_scaled).const_smul (4 : ℝ)
  have hplt : ∀ x, ‖p x‖ < 2 := fun x => by
    have hlt := hsmall (scaled x) (by nlinarith [norm_scaled_lt x, norm_nonneg (scaled x)])
    simp only [p, norm_smul, Real.norm_ofNat]
    linarith
  have hrad : ∀ x, 2 < 4 + (p x).re := fun x => by
    linarith [(abs_le.1 ((Complex.abs_re_le_norm (p x)).trans (hplt x).le)).1,
      (abs_lt.1 ((Complex.abs_re_le_norm (p x)).trans_lt (hplt x))).1]
  have hsq : ∀ x : E4, |x 0| < 2 → 3 / 4 < 1 - (x 0 / 4) ^ 2 := fun x hx => by
    nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  have hcoords : ∀ x : E4, |x 0| < 2 → radial (Y x) = 4 + (p x).re ∧ Y x 2 = (p x).im ∧
      Y x 3 = x 3 ∧ Y x 0 < 0 := fun x hx => by
    have h1 := hsq x hx
    have h2 := hrad x
    refine ⟨?_, by simp [Y], by simp [Y], ?_⟩
    · simp [radial, Y, mul_pow, Real.sq_sqrt (show 0 ≤ 4 + (p x).re by linarith),
        Real.sq_sqrt (show 0 ≤ 1 - (x 0 / 4) ^ 2 by linarith)]
      ring
    · have : 0 < √(4 + (p x).re) * √(1 - (x 0 / 4) ^ 2) :=
        mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
      simpa [Y] using this
  have hne : ∀ y : E4, y 0 < 0 → 2 < ‖y - spot‖ := fun y hy => by
    have h : |(y - spot) 0| ≤ ‖y - spot‖ := PiLp.norm_apply_le (y - spot) 0
    rw [PiLp.sub_apply, spot_apply.1, abs_of_neg (by linarith)] at h
    linarith
  have hne' : ∀ y : E4, y 0 < 0 → y ≠ spot := fun y hy =>
    ne_spot_of_far (by linarith [hne y hy])
  have hY : ∀ x : E4, |x 0| < 2 → ContDiffAt ℝ ∞ Y x := fun x hx => by
    have hs : ContDiffAt ℝ ∞ (fun x : E4 => √(4 + (p x).re)) x :=
      (contDiffAt_const.add (Complex.reCLM.contDiff.comp hp).contDiffAt).sqrt
        (by simp only [Function.comp_apply, Complex.reCLM_apply]; linarith [hrad x])
    have hq : ContDiffAt ℝ ∞ (fun x : E4 => x 0 / 4) x := (contDiff_coord 0).contDiffAt.div_const _
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [Y] using (hs.mul ((contDiffAt_const.sub (hq.pow 2)).sqrt
        (by linarith [hsq x hx]))).neg
    · simpa [Y] using (hs.mul hq).neg
    · simpa [Y, Function.comp_def] using (Complex.imCLM.contDiff.comp hp).contDiffAt (x := x)
    · simpa [Y] using (contDiff_coord 3).contDiffAt (x := x)
  -- the left inverse
  let w : E4 → ℂ := fun y => Θ' ((1 / 4 : ℝ) • merid y)
  let a : E4 → ℝ := alongTorus
  let back : E4 → ℂ := fun y => (20 * √(bandSq (a y) / (4 - 3 * (400 * ‖w y‖ ^ 2)))) • w y
  let g : E4 → E4 := fun y => !₂[a y, (back y).re, (back y).im, y 3]
  let V : Set E4 := {y | y 0 < 0 ∧ 300 * ‖w y‖ ^ 2 < 1}
  have hmerid : ContDiff ℝ ∞ merid := Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_radial.sub contDiff_const).prodMk (contDiff_coord 2))
  have hw : ContDiff ℝ ∞ w := hΘ'.comp (hmerid.const_smul (1 / 4 : ℝ))
  have hVo : IsOpen V := (isOpen_lt (contDiff_coord 0).continuous continuous_const).inter
    (isOpen_lt (continuous_const.mul (hw.continuous.norm.pow 2)) continuous_const)
  have hwY : ∀ x : E4, |x 0| < 2 → w (Y x) = scaled x ∧ merid (Y x) = p x := fun x hx => by
    obtain ⟨h1, h2, -, -⟩ := hcoords x hx
    have e : merid (Y x) = p x := Complex.ext (by simp [merid, h1]) (by simp [merid, h2])
    refine ⟨?_, e⟩
    simp only [w, e, p, smul_smul]
    norm_num [hinv]
  have hgV : ContDiffOn ℝ ∞ g V := fun y hy => by
    refine ContDiffAt.contDiffWithinAt ?_
    have hr : 0 < radial y := by
      unfold radial
      nlinarith [hy.1, sq_nonneg (y 1)]
    have ha : ContDiffAt ℝ ∞ a y := (contDiffAt_const.mul (contDiff_coord 1).contDiffAt).neg.div
      (contDiff_radial.contDiffAt.sqrt hr.ne') (Real.sqrt_pos.2 hr).ne'
    have hden : 0 < 4 - 3 * (400 * ‖w y‖ ^ 2) := by linarith [hy.2]
    have hb : ContDiffAt ℝ ∞ back y :=
      (contDiffAt_const.mul (((contDiff_bandSq.contDiffAt.comp y ha).div
        (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.mul
          (hw.contDiffAt.norm_sq ℝ)))) hden.ne').sqrt
            (div_pos (bandSq_pos (a y)) hden).ne')).smul
        hw.contDiffAt
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [g] using ha
    · simpa [g, Function.comp_def] using Complex.reCLM.contDiff.contDiffAt.comp y hb
    · simpa [g, Function.comp_def] using Complex.imCLM.contDiff.contDiffAt.comp y hb
    · simpa [g] using (contDiff_coord 3).contDiffAt (x := y)
  have hgY : ∀ x : E4, |x 0| < 2 → g (Y x) = x := fun x hx => by
    obtain ⟨hr, -, h3, -⟩ := hcoords x hx
    have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 4 + (p x).re by linarith [hrad x])
    have ea : a (Y x) = x 0 := by
      simp only [a, alongTorus, hr]
      simp [Y]
      field_simp
    have eb : back (Y x) = across x := by
      simp only [back, ea, (hwY x hx).1, norm_scaled_sq]
      have hF := bandSq_pos (x 0)
      set r := ‖across x‖ ^ 2 with hr'
      have hr0 : 0 ≤ r := sq_nonneg _
      have hq : 0 < bandSq (x 0) + 3 * r := by linarith
      have hd : 4 - 3 * (400 * (r / (100 * (bandSq (x 0) + 3 * r)))) =
          4 * bandSq (x 0) / (bandSq (x 0) + 3 * r) := by
        field_simp
        ring
      rw [hd, show bandSq (x 0) / (4 * bandSq (x 0) / (bandSq (x 0) + 3 * r)) =
        (bandSq (x 0) + 3 * r) / 2 ^ 2 by field_simp; norm_num, Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq (by norm_num), scaled, ← hr', smul_smul]
      have := Real.sqrt_pos.2 hq
      rw [show 20 * (√(bandSq (x 0) + 3 * r) / 2) * (1 / 10 / √(bandSq (x 0) + 3 * r)) = 1 by
        field_simp; ring, one_smul]
    ext i
    fin_cases i
    · simpa [g] using ea
    · simp [g, eb, across]
    · simp [g, eb, across]
    · simpa [g] using h3
  -- the ball
  have hU : IsOpen {x : E4 | |x 0| < 2} :=
    isOpen_lt (contDiff_coord 0).continuous.abs continuous_const
  have hcU : closedBall (0 : E4) 1 ⊆ {x : E4 | |x 0| < 2} := fun x hx => by
    have h : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    rw [mem_closedBall_zero_iff] at hx
    show |x 0| < 2
    linarith
  have hopen : IsOpen ({z : E4 | z ≠ 0} ∩ uninvert ⁻¹' V) :=
    ContinuousOn.isOpen_inter_preimage
      (fun z hz => (contDiffAt_uninvert hz).continuousAt.continuousWithinAt)
      isOpen_compl_singleton hVo
  obtain ⟨S, b, hS, hb⟩ := exists_ball_of_leftInverse 3 hU hcU (φ := invert ∘ Y)
    (g := g ∘ uninvert)
    (fun x hx => ((contDiffAt_invert (hne' _ (hcoords x hx).2.2.2)).comp x
      (hY x hx)).contDiffWithinAt)
    hopen (fun x hx => ⟨invert_ne_zero (hne' _ (hcoords x hx).2.2.2), by
      show uninvert (invert (Y x)) ∈ V
      rw [uninvert_invert (hne' _ (hcoords x hx).2.2.2)]
      exact ⟨(hcoords x hx).2.2.2, by rw [(hwY x hx).1]; exact norm_scaled_lt x⟩⟩)
    (fun z hz => ((hgV.contDiffAt (hVo.mem_nhds hz.2)).comp z
      (contDiffAt_uninvert hz.1)).contDiffWithinAt)
    fun x hx => by
      simp only [Function.comp_apply, uninvert_invert (hne' _ (hcoords x hx).2.2.2), hgY x hx]
  simp only [Function.comp_apply] at hb
  refine ⟨Y, S, b, hS, hb, ?_, fun y hy hy0 hal => ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hSx : |S x 0| < 2 := by
      rw [mem_closedBall_zero_iff] at hx
      have h : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
      rcases hS with rfl | rfl
      · simp; linarith
      · rw [flipCoord_apply, if_neg (by decide)]; linarith
    have h := hne _ (hcoords _ hSx).2.2.2
    rw [hb, mem_ball_zero_iff, norm_invert, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  · have hwn : ‖w y‖ = 1 / 20 := (hon (w y)).1 (by
      have h := hy.2
      rw [torusEq, sub_eq_zero] at h
      simp only [w, hinv', Complex.smul_re, Complex.smul_im, smul_eq_mul, merid]
      convert h using 3 <;> ring)
    obtain ⟨x, hx⟩ : ∃ x, x = g y := ⟨_, rfl⟩
    have hr : 0 < radial y := by
      unfold radial
      nlinarith [sq_nonneg (y 1)]
    have hx0 : x 0 = a y := by simp [hx, g]
    have hacr : across x = (20 * √(bandSq (a y))) • w y := by
      have e : back y = (20 * √(bandSq (a y))) • w y := by
        simp only [back, hwn]
        norm_num
      rw [← e]
      apply Complex.ext <;> simp [across, hx, g]
    have hn2 : ‖across x‖ ^ 2 = bandSq (x 0) := by
      rw [hacr, norm_smul, mul_pow, hwn, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (bandSq_pos _).le, hx0]
      ring
    have hsc : scaled x = w y := by
      have hs := Real.sqrt_pos.2 (bandSq_pos (a y))
      rw [scaled, hn2, hacr, smul_smul, hx0,
        show bandSq (a y) + 3 * bandSq (a y) = 2 ^ 2 * bandSq (a y) by ring, Real.sqrt_mul' _
          (bandSq_pos _).le, Real.sqrt_sq two_pos.le,
        show 1 / 10 / (2 * √(bandSq (a y))) * (20 * √(bandSq (a y))) = 1 by field_simp; norm_num,
        one_smul]
    have hp' : p x = merid y := by
      simp only [p, hsc, w, hinv', smul_smul]
      norm_num
    have hx3 : x 3 = 0 := by simp [hx, g, hy.1]
    refine ⟨x, ?_, hx3, ?_⟩
    · have hn : ‖x‖ ^ 2 = x 0 ^ 2 + ‖across x‖ ^ 2 := by
        rw [norm_across_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [hx3]
        ring
      have hlt : x 0 ^ 2 < 16 / 25 := by
        rw [hx0]
        nlinarith [sq_abs (a y), abs_nonneg (a y)]
      have : x 0 ^ 2 + bandSq (x 0) < 1 := by
        rcases le_or_gt (2 / 5) (x 0 ^ 2) with h | h
        · rw [bandSq_of_le h]; linarith
        · linarith [(bandSq_bounds (x 0)).2]
      nlinarith [norm_nonneg x]
    · have hsr := Real.sqrt_pos.2 hr
      have e1 : √(4 + (p x).re) = √(radial y) := by simp [hp', merid]
      have e0 : √(1 - (x 0 / 4) ^ 2) = -y 0 / √(radial y) := by
        rw [hx0, Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (by linarith) hsr)]
        simp only [a, alongTorus]
        field_simp
        rw [Real.sq_sqrt hr.le]
        simp [radial]
      ext i
      fin_cases i
      · simp [Y, e1, e0]
        field_simp
      · simp [Y, e1, hx0, a, alongTorus]
        field_simp
      · simp [Y, hp', merid]
      · simp [Y, hx3, hy.1]
  · obtain ⟨hr, h2, h3, h0⟩ := hcoords x hx
    obtain ⟨c, hc, e⟩ := hray (scaled x)
    have hal : alongTorus (Y x) = x 0 := by
      have hs := Real.sqrt_pos.2 (show (0 : ℝ) < 4 + (p x).re by linarith [hrad x])
      simp only [alongTorus, hr]
      simp [Y]
      field_simp
    refine ⟨hY x hx, h3, hne' _ h0, hal, ?_, by simpa [horiz] using h0,
      4 * c * (1 / 10 / √(bandSq (x 0) + 3 * ‖across x‖ ^ 2)), ?_, ?_⟩
    · have hfar := hne _ h0
      rw [mem_carrier_iff, uninvert_invert (hne' _ h0), norm_invert]
      have key : torusEq (Y x) = 0 ↔ x 1 ^ 2 + x 2 ^ 2 = bandSq (x 0) := by
        rw [← norm_scaled_eq_iff, ← hon (scaled x), torusEq, sub_eq_zero, hr, h2]
        simp only [p, add_sub_cancel_left, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      exact ⟨fun h => ⟨h3 ▸ h.2.2.1, key.1 h.2.2.2⟩, fun h =>
        ⟨invert_ne_zero (hne' _ h0), inv_le_one_of_one_le₀ (by linarith),
          h3.trans h.1, key.2 h.2⟩⟩
    · have := bandSq_pos (x 0)
      positivity
    · rw [(hwY x hx).2]
      show (4 : ℝ) • Θ (scaled x) = _
      rw [e, scaled, smul_smul, smul_smul]

end Lasagna.StandardHandle

end
