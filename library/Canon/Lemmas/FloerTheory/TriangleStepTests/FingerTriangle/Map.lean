/-
An explicit map of the disc onto the triangle between the meridian, the longitude and the finger.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordFinger
import Canon.Lemmas.HeegaardFloer.TorusModel
import Mathlib.Tactic

/-!
# The triangle of the finger move

On the torus of two angles the meridian `y = π`, the longitude `x = π` and the finger
`x = π + cos y` bound a triangle with `π / 2 ≤ y ≤ π`.  An explicit map of the closed disc sends
the three arcs between `-i`, `i` and `-1` to its three sides and the open disc smoothly into its
inside.

## Main definitions

* `FloerTheory.FingerTriangle.level`, `FloerTheory.FingerTriangle.share`: coordinates on the disc.
* `FloerTheory.FingerTriangle.planeMap`: the map to the plane over the torus.
* `FloerTheory.FingerTriangle.recover`: its inverse.

## Main results

* `FloerTheory.FingerTriangle.continuousOn_planeMap`, `contDiffAt_planeMap`.
* `FloerTheory.FingerTriangle.proj_planeMap_right`, `proj_planeMap_upper`, `proj_planeMap_lower`:
  the sides.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer
open FloerAnalysis.CliffordFinger TorusSphereMaps

noncomputable section

namespace FloerTheory.FingerTriangle

/-- Zero on the right half of the circle, the height of the chord on the left half. -/
def level (z : ℂ) : ℝ := (√(1 - z.im ^ 2) - z.re) / 2

/-- The place between the two left arcs: `-1` below and `1` above. -/
def share (z : ℂ) : ℝ := z.im / √(1 - level z ^ 2)

/-- The map of the disc to the triangle in the plane over the torus. -/
def planeMap (z : ℂ) : ℂ :=
  ⟨π - (1 + share z) / 2 * Real.cos (π / 2 * level z), π - π / 2 * level z⟩

/-- The real part of a point of the disc is bounded by the half chord. -/
theorem abs_re_le_sqrt {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.re| ≤ √(1 - z.im ^ 2) := by
  refine Real.abs_le_sqrt ?_
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg z]

/-- The level lies between zero and the half chord. -/
theorem level_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ level z ∧ level z ≤ √(1 - z.im ^ 2) ∧ level z ≤ 1 := by
  have h := abs_le.1 (abs_re_le_sqrt hz)
  have h1 : √(1 - z.im ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z.im])
  unfold level
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The share lies between minus one and one. -/
theorem abs_share_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |share z| ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := level_mem hz
  have hi : z.im ^ 2 ≤ 1 := by
    nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im, sq_abs z.im]
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.im ^ 2 by linarith)
  rw [share, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ (Real.abs_le_sqrt ?_) (Real.sqrt_nonneg _)
  nlinarith

/-- On a point of the open disc the level is strictly between zero and the half chord. -/
theorem level_mem_ball {z : ℂ} (hz : ‖z‖ < 1) :
    0 < level z ∧ level z < √(1 - z.im ^ 2) ∧ level z < 1 ∧ 0 < 1 - z.im ^ 2 := by
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  have hp : 0 < 1 - z.im ^ 2 := by nlinarith [norm_nonneg z, sq_nonneg z.re]
  have hr : |z.re| < √(1 - z.im ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [sq_abs]
    nlinarith [norm_nonneg z]
  have h := abs_lt.1 hr
  have h1 : √(1 - z.im ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg z.im])
  unfold level
  exact ⟨by linarith, by linarith, by linarith, hp⟩

/-- On the open disc the share is strictly inside. -/
theorem abs_share_lt {z : ℂ} (hz : ‖z‖ < 1) : |share z| < 1 := by
  obtain ⟨h0, h1, -, hp⟩ := level_mem_ball hz
  have hsq := Real.sq_sqrt hp.le
  have hlt : |z.im| < √(1 - level z ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [sq_abs]
    nlinarith
  rw [share, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_one ((abs_nonneg _).trans_lt hlt)]
  exact hlt

/-- The values lie in a box narrower than a turn. -/
theorem planeMap_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (planeMap z).re ∈ Icc (π - 1) π ∧ (planeMap z).im ∈ Icc (π / 2) π := by
  obtain ⟨h0, -, h1⟩ := level_mem hz
  have hs := abs_le.1 (abs_share_le hz)
  have hc0 : 0 ≤ Real.cos (π / 2 * level z) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hc1 := Real.cos_le_one (π / 2 * level z)
  simp only [planeMap, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- The level is continuous. -/
theorem continuous_level : Continuous level :=
  ((Real.continuous_sqrt.comp (continuous_const.sub (Complex.continuous_im.pow 2))).sub
    Complex.continuous_re).div_const 2

/-- The map is continuous on the closed disc. -/
theorem continuousOn_planeMap : ContinuousOn planeMap (closedBall 0 1) := by
  have hp : ContinuousOn (fun z => (1 + share z) / 2 * Real.cos (π / 2 * level z))
      (closedBall 0 1) := by
    intro z hz
    have hcos : ContinuousAt (fun w => Real.cos (π / 2 * level w)) z :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_level)).continuousAt
    rcases (level_mem (mem_closedBall_zero_iff.1 hz)).2.2.lt_or_eq with hlt | heq
    · have hne : √(1 - level z ^ 2) ≠ 0 := by
        have h0 := (level_mem (mem_closedBall_zero_iff.1 hz)).1
        exact (Real.sqrt_pos.2 (by nlinarith)).ne'
      refine (((continuousAt_const.add ?_).div_const 2).mul hcos).continuousWithinAt
      exact Complex.continuous_im.continuousAt.div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_level.pow 2))).continuousAt hne
    · have h0 : (1 + share z) / 2 * Real.cos (π / 2 * level z) = 0 := by
        rw [heq, mul_one, Real.cos_pi_div_two, mul_zero]
      rw [ContinuousWithinAt, h0]
      have hlim : Tendsto (fun w => |Real.cos (π / 2 * level w)|) (𝓝[closedBall 0 1] z) (𝓝 0) := by
        have := (hcos.abs).tendsto.mono_left (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1))
        rwa [heq, mul_one, Real.cos_pi_div_two, abs_zero] at this
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hs := abs_le.1 (abs_share_le (mem_closedBall_zero_iff.1 hw))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have he : planeMap = fun z => (((π - (1 + share z) / 2 * Real.cos (π / 2 * level z) : ℝ)) : ℂ) +
      ((π - π / 2 * level z : ℝ) : ℂ) * Complex.I := funext fun z =>
    (Complex.re_add_im (planeMap z)).symm
  rw [he]
  refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hp)).add ?_
  exact ((Complex.continuous_ofReal.comp
    (continuous_const.sub (continuous_const.mul continuous_level))).mul
      continuous_const).continuousOn

/-- The map is smooth inside the disc. -/
theorem contDiffAt_planeMap {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ ∞ planeMap z := by
  obtain ⟨h0, -, h1, hp⟩ := level_mem_ball hz
  have hre : ContDiffAt ℝ ∞ (fun w : ℂ => w.re) z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun w : ℂ => w.im) z := Complex.imCLM.contDiff.contDiffAt
  have hl : ContDiffAt ℝ ∞ level z :=
    (((contDiffAt_const.sub (him.pow 2)).sqrt hp.ne').sub hre).div_const 2
  have hs : ContDiffAt ℝ ∞ share z :=
    him.div ((contDiffAt_const.sub (hl.pow 2)).sqrt (by nlinarith))
      (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hc : ContDiffAt ℝ ∞ (fun w => Real.cos (π / 2 * level w)) z :=
    (contDiffAt_const.mul hl).cos
  have he : planeMap = fun w => (((π - (1 + share w) / 2 * Real.cos (π / 2 * level w) : ℝ)) : ℂ) +
      ((π - π / 2 * level w : ℝ) : ℂ) * Complex.I := funext fun w =>
    (Complex.re_add_im (planeMap w)).symm
  rw [he]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub (((contDiffAt_const.add hs).div_const 2).mul hc))).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub (contDiffAt_const.mul hl))).mul contDiffAt_const)

/-- The inverse of the map away from the vertex at height `π / 2`. -/
def recover (w : ℂ) : ℂ :=
  let l := 2 / π * (π - w.im)
  let i := (2 * (π - w.re) / Real.cos (π / 2 * l) - 1) * √(1 - l ^ 2)
  ⟨√(1 - i ^ 2) - 2 * l, i⟩

/-- Equal angles less than a turn apart. -/
theorem eq_of_exp_eq {a b : ℝ} (hab : |a - b| < 2 * π) (he : Circle.exp a = Circle.exp b) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  rw [show a - b = m * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h1 : |(m : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have h2 : |m| < 1 := by exact_mod_cast h1
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 h2
  simpa using hm

/-- The right half of the circle goes to the meridian. -/
theorem proj_planeMap_right {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    AngleTorus.proj (planeMap z) = lowerCircle 0 (Circle.exp (planeMap z).re) ∧
      (planeMap z).im = π := by
  have h : level z = 0 := by
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply, hz] at hn
    rw [level, show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre, sub_self, zero_div]
  have hi : (planeMap z).im = π := by simp [planeMap, h]
  refine ⟨?_, hi⟩
  show AngleTorus.mk _ (Circle.exp _) = _
  rw [hi]
  rfl

/-- On the left half the level is the half chord. -/
theorem level_left {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    level z = -z.re ∧ 1 - level z ^ 2 = z.im ^ 2 := by
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply, hz] at hn
  have h : level z = -z.re := by
    rw [level, show 1 - z.im ^ 2 = (-z.re) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
    ring
  exact ⟨h, by rw [h]; linarith⟩

/-- The lower left quarter of the circle goes to the longitude. -/
theorem proj_planeMap_lower {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) (him : z.im ≤ 0) :
    AngleTorus.proj (planeMap z) = upperCircle 0 (Circle.exp (planeMap z).im) ∧
      (planeMap z).re = π := by
  obtain ⟨hl, hs⟩ := level_left hz hre
  have hr : (planeMap z).re = π := by
    rcases him.lt_or_eq with hlt | heq
    · have : share z = -1 := by
        rw [share, hs, Real.sqrt_sq_eq_abs, abs_of_neg hlt, div_neg, div_self hlt.ne]
      simp [planeMap, this]
    · have h1 : level z = 1 := by
        have hn := Complex.sq_norm z
        rw [Complex.normSq_apply, hz, heq] at hn
        rw [hl]
        nlinarith
      simp [planeMap, h1]
  refine ⟨?_, hr⟩
  show AngleTorus.mk (Circle.exp _) _ = _
  rw [hr]
  rfl

/-- The upper left quarter of the circle goes to the finger. -/
theorem proj_planeMap_upper {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) (him : 0 ≤ z.im) :
    AngleTorus.proj (planeMap z) = finger 0 (Circle.exp (planeMap z).im) ∧
      (planeMap z).re = π + Real.cos (planeMap z).im := by
  obtain ⟨hl, hs⟩ := level_left hz hre
  have hr : (planeMap z).re = π + Real.cos (planeMap z).im := by
    simp only [planeMap, Real.cos_pi_sub]
    rcases him.lt_or_eq with hlt | heq
    · have : share z = 1 := by
        rw [share, hs, Real.sqrt_sq_eq_abs, abs_of_pos hlt, div_self hlt.ne']
      rw [this]
      ring
    · have h1 : level z = 1 := by
        have hn := Complex.sq_norm z
        rw [Complex.normSq_apply, hz, ← heq] at hn
        rw [hl]
        nlinarith
      simp [h1]
  refine ⟨?_, hr⟩
  show AngleTorus.mk (Circle.exp _) _ = AngleTorus.mk (Circle.exp _) _
  rw [hr, fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- Values at the vertices. -/
theorem planeMap_vertices :
    planeMap (-Complex.I) = ⟨π, π⟩ ∧ planeMap (-1) = ⟨π, π / 2⟩ ∧
      planeMap Complex.I = ⟨π - 1, π⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [planeMap, level, share]
  · simp [planeMap, level, share]
    ring
  · simp [planeMap, level, share]

end FloerTheory.FingerTriangle

end
