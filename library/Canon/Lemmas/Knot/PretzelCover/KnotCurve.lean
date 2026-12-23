/-
The branch set of a pretzel cover as a closed curve.
-/
import Canon.Lemmas.Knot.PretzelCover.Radius
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The branch set as a closed curve

For odd `p₀, p₁, p₂` the branch set is run through by a curve of period `4π`: in the `n`-th of six
segments of length `2π/3` it goes clockwise past the band at the angle `-2πn/3`, upwards for even
`n` and downwards for odd `n`, and between the bands it stays on one of the two circles.

## Main definitions

* `Knot.PretzelCover.curveParam`, `curveAngle`, `curveShift`: the coordinates `a`, longitude and
  `s` of the curve.
* `Knot.PretzelCover.curvePoint`: the curve in `ℝ⁴`.

## Main results

* `Knot.PretzelCover.range_curvePoint`: the curve fills the branch set.
-/

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot.PretzelCover

/-- The band that the `n`-th segment passes. -/
def segBand (n : ℤ) : Fin 3 := ⟨((-n) % 3).toNat, by omega⟩

/-- The direction of the `n`-th segment: up for even `n`. -/
def segDir (n : ℤ) : ℝ := if Even n then 1 else -1

/-- The parameter `a` at the offset `u` in the `n`-th segment. -/
def segParam (n : ℤ) (u : ℝ) : ℝ := segDir n * strandParam u

/-- The strand coordinate at the offset `u` in the `n`-th segment. -/
def segCoord (p : Fin 3 → ℤ) (n : ℤ) (u : ℝ) : ℂ :=
  strandCoord (p (segBand n)) (-segDir n) (segParam n u)

/-- The longitude at the offset `u` in the `n`-th segment. -/
def segAngle (p : Fin 3 → ℤ) (n : ℤ) (u : ℝ) : ℝ :=
  -(n * (2 * π / 3)) + if |u| < 1 / 2 then (segCoord p n u).re else -u

/-- The segment in which the parameter `x` lies. -/
def segIndex (x : ℝ) : ℤ := ⌊x / (2 * π / 3) + 1 / 2⌋

/-- The offset of the parameter `x` from the middle of its segment. -/
def segOffset (x : ℝ) : ℝ := x - segIndex x * (2 * π / 3)

/-- The parameter `a` along the curve. -/
def curveParam (x : ℝ) : ℝ := segParam (segIndex x) (segOffset x)

/-- The longitude along the curve. -/
def curveAngle (p : Fin 3 → ℤ) (x : ℝ) : ℝ := segAngle p (segIndex x) (segOffset x)

/-- The coordinate `s` along the curve. -/
def curveShift (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) : ℝ :=
  σ * (segCoord p (segIndex x) (segOffset x)).im

/-- The curve in `ℝ⁴`. -/
def curvePoint (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  outerPoint ((√(1 - curveShift σ p x ^ 2) : ℂ) * Circle.exp (curveAngle p x)) (curveShift σ p x)
    (curveParam x) (√(1 - curveParam x ^ 2))

/-! ### Segments -/

theorem segDir_eq (n : ℤ) : segDir n = 1 ∨ segDir n = -1 := by
  unfold segDir
  split_ifs <;> simp

theorem segDir_add_one (n : ℤ) : segDir (n + 1) = -segDir n := by
  unfold segDir
  by_cases h : Even n <;> simp [h]

theorem segDir_add_three (n : ℤ) : segDir (n + 3) = -segDir n := by
  rw [show n + 3 = n + 1 + 1 + 1 by ring, segDir_add_one, segDir_add_one, segDir_add_one, neg_neg]

theorem segBand_add_three (n : ℤ) : segBand (n + 3) = segBand n := by
  refine Fin.ext ?_
  show (-(n + 3) % 3).toNat = (-n % 3).toNat
  omega

theorem exists_bandAngle_segBand (n : ℤ) :
    ∃ k : ℤ, bandAngle (segBand n) = -(n * (2 * π / 3)) + 2 * π * k := by
  refine ⟨-((-n) / 3), ?_⟩
  have h : ((((-n) % 3).toNat : ℕ) : ℝ) = -(n : ℝ) - 3 * (((-n) / 3 : ℤ) : ℝ) := by
    have e : ((((-n) % 3).toNat : ℕ) : ℤ) = -n - 3 * ((-n) / 3) := by omega
    exact_mod_cast e
  rw [bandAngle, show ((segBand n : Fin 3) : ℕ) = ((-n) % 3).toNat from rfl, h]
  push_cast
  ring

theorem segOffset_mem (x : ℝ) : segOffset x ∈ Ico (-(π / 3)) (π / 3) := by
  have hT : (0 : ℝ) < 2 * π / 3 := by positivity
  have h₁ := Int.floor_le (x / (2 * π / 3) + 1 / 2)
  have h₂ := Int.lt_floor_add_one (x / (2 * π / 3) + 1 / 2)
  rw [segOffset, segIndex]
  have e : x = x / (2 * π / 3) * (2 * π / 3) := by field_simp
  constructor <;> nlinarith [pi_pos]

theorem abs_segOffset_le (x : ℝ) : |segOffset x| ≤ π / 3 :=
  abs_le.2 ⟨(segOffset_mem x).1, (segOffset_mem x).2.le⟩

theorem eq_add_segOffset (x : ℝ) : x = segIndex x * (2 * π / 3) + segOffset x := by
  rw [segOffset]
  ring

theorem segIndex_eq {x : ℝ} {n : ℤ} (h₁ : -(π / 3) ≤ x - n * (2 * π / 3))
    (h₂ : x - n * (2 * π / 3) < π / 3) : segIndex x = n := by
  have hT : (0 : ℝ) < 2 * π / 3 := by positivity
  have e : x = x / (2 * π / 3) * (2 * π / 3) := by field_simp
  rw [segIndex, Int.floor_eq_iff]
  constructor <;> nlinarith [pi_pos]

theorem segIndex_add_six (x : ℝ) : segIndex (x + 4 * π) = segIndex x + 6 := by
  refine segIndex_eq ?_ ?_ <;> push_cast <;>
    linarith [(segOffset_mem x).1, (segOffset_mem x).2, eq_add_segOffset x]

theorem segBand_add_six (n : ℤ) : segBand (n + 6) = segBand n := by
  rw [show n + 6 = n + 3 + 3 by ring, segBand_add_three, segBand_add_three]

theorem segDir_add_six (n : ℤ) : segDir (n + 6) = segDir n := by
  rw [show n + 6 = n + 3 + 3 by ring, segDir_add_three, segDir_add_three, neg_neg]

theorem segOffset_add_six (x : ℝ) : segOffset (x + 4 * π) = segOffset x := by
  rw [segOffset, segOffset, segIndex_add_six]
  push_cast
  ring

theorem curveParam_add_six (x : ℝ) : curveParam (x + 4 * π) = curveParam x := by
  simp only [curveParam, segParam, segIndex_add_six, segOffset_add_six, segDir_add_six]

theorem curveShift_add_six (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) :
    curveShift σ p (x + 4 * π) = curveShift σ p x := by
  simp only [curveShift, segCoord, segParam, segIndex_add_six, segOffset_add_six, segDir_add_six,
    segBand_add_six]

theorem curveAngle_add_six (p : Fin 3 → ℤ) (x : ℝ) :
    curveAngle p (x + 4 * π) = curveAngle p x + -2 * (2 * π) := by
  simp only [curveAngle, segAngle, segCoord, segParam, segIndex_add_six, segOffset_add_six,
    segDir_add_six, segBand_add_six]
  push_cast
  ring

/-! ### The ends of the segments -/

variable {p : Fin 3 → ℤ}

theorem segParam_of_half_le {n : ℤ} {u : ℝ} (hu : 1 / 2 ≤ |u|) :
    segParam n u = if 0 ≤ u then segDir n else -segDir n := by
  unfold segParam
  split_ifs with h
  · rw [strandParam_of_ge_half (by rwa [abs_of_nonneg h] at hu), mul_one]
  · rw [strandParam_of_le_neg_half (by rw [abs_of_neg (not_le.1 h)] at hu; linarith), mul_neg,
      mul_one]

theorem half_lt_abs_segParam {n : ℤ} {u : ℝ} (hu : 3 / 8 ≤ |u|) : 1 / 2 < |segParam n u| := by
  rw [segParam, abs_mul, show |segDir n| = 1 by rcases segDir_eq n with h | h <;> simp [h], one_mul]
  rcases le_abs.1 hu with h | h
  · exact (half_lt_strandParam h).trans_le (le_abs_self _)
  · refine lt_of_lt_of_le (half_lt_strandParam h) ?_
    rw [strandParam_neg]
    exact neg_le_abs _

theorem segCoord_im_eq_zero {n : ℤ} {u : ℝ} (hu : 3 / 8 ≤ |u|) : (segCoord p n u).im = 0 := by
  rw [segCoord, strandCoord_im, halfHeight_eq_zero _ (half_lt_abs_segParam hu).le, mul_zero]

variable (hp : ∀ i, Odd (p i))
include hp

/-- At the ends of a segment a strand runs along the middle line of its disc. -/
theorem segCoord_re_of_ge {n : ℤ} {u : ℝ} (h₀ : 7 / 16 ≤ |u|) (h₁ : |u| ≤ 1 / 2) :
    (segCoord p n u).re = -u := by
  have hrad : strandRadius (segParam n u) = 2 * |u| := by
    have hd : segParam n u ^ 2 = strandParam |u| ^ 2 := by
      rw [segParam, mul_pow, show segDir n ^ 2 = 1 by rcases segDir_eq n with h | h <;> simp [h],
        one_mul]
      rcases abs_choice u with e | e <;> rw [e]
      rw [strandParam_neg, neg_sq]
    have hsame : strandRadius (segParam n u) = strandRadius (strandParam |u|) := by
      simp only [strandRadius, hd]
    rw [hsame]
    rcases h₁.lt_or_eq with h | h
    · exact strandRadius_strandParam h₀ h
    · rw [h, strandParam_of_ge_half le_rfl, strandRadius_of_one (by norm_num)]
      norm_num
  have hcos : cos (p (segBand n) * π * twistShare (segParam n u)) =
      if 0 < segParam n u then 1 else -1 := by
    have := half_lt_abs_segParam (n := n) (show 3 / 8 ≤ |u| by linarith)
    split_ifs with h
    · rw [abs_of_pos h] at this
      simp [twistShare_of_ge this.le]
    · rw [abs_of_nonpos (not_lt.1 h)] at this
      obtain ⟨k, hk⟩ := hp (segBand n)
      rw [twistShare_of_le (by linarith), mul_one, hk]
      push_cast
      rw [show (2 * (k : ℝ) + 1) * π = π + (k : ℝ) * (2 * π) by ring, cos_add_int_mul_two_pi,
        cos_pi]
  have hu : 0 < |u| := by linarith
  have hpos : 0 < segParam n u ↔ 0 < segDir n * u := by
    rcases le_abs.1 (show 3 / 8 ≤ |u| by linarith) with h | h
    · have := half_lt_strandParam h
      rcases segDir_eq n with e | e <;> rw [segParam, e] <;> constructor <;> intro <;> linarith
    · have := half_lt_strandParam h
      rw [strandParam_neg] at this
      rcases segDir_eq n with e | e <;> rw [segParam, e] <;> constructor <;> intro <;> linarith
  rw [segCoord, strandCoord_re, hrad, hcos, if_congr hpos rfl rfl]
  rcases segDir_eq n with e | e <;> rcases abs_choice u with e' | e' <;> rw [e, e'] <;>
    split_ifs <;> linarith

theorem segAngle_of_ge {n : ℤ} {u : ℝ} (h₀ : 7 / 16 ≤ |u|) :
    segAngle p n u = -(n * (2 * π / 3) + u) := by
  unfold segAngle
  split_ifs with h
  · rw [segCoord_re_of_ge hp h₀ h.le]
    ring
  · ring

omit hp in
theorem segAngle_of_lt {n : ℤ} {u : ℝ} (h : |u| < 1 / 2) :
    segAngle p n u = -(n * (2 * π / 3)) + (segCoord p n u).re := by
  rw [segAngle, if_pos h]

theorem segAngle_of_le {n : ℤ} {u : ℝ} (h : |u| ≤ 1 / 2) :
    segAngle p n u = -(n * (2 * π / 3)) + (segCoord p n u).re := by
  rcases h.lt_or_eq with h' | h'
  · exact segAngle_of_lt h'
  · rw [segAngle_of_ge hp (by linarith), segCoord_re_of_ge hp (by linarith) h]
    ring

/-- Near a segment the curve is given by the formulas of that segment. -/
theorem curve_eq_segment {n : ℤ} {x : ℝ} (h : |x - n * (2 * π / 3)| < 2 * π / 3 - 1 / 2) :
    curveParam x = segParam n (x - n * (2 * π / 3)) ∧
      curveAngle p x = segAngle p n (x - n * (2 * π / 3)) ∧
      (∀ σ, curveShift σ p x = σ * (segCoord p n (x - n * (2 * π / 3))).im) := by
  set u := x - n * (2 * π / 3) with hu
  by_cases hn : segIndex x = n
  · simp only [curveParam, curveAngle, curveShift, segOffset, hn, ← hu, and_self, implies_true]
  have hπ := pi_gt_three
  rw [abs_lt] at h
  obtain ⟨hm, hbig, hother⟩ : (segIndex x = n + 1 ∧ 0 ≤ u ∨ segIndex x = n - 1 ∧ u < 0) ∧
      1 / 2 ≤ |u| ∧ 1 / 2 ≤ |segOffset x| := by
    rcases lt_or_ge u (-(π / 3)) with hl | hl
    · have e : segIndex x = n - 1 := segIndex_eq (by push_cast; linarith) (by push_cast; linarith)
      exact ⟨Or.inr ⟨e, by linarith⟩, le_abs.2 (Or.inr (by linarith)),
        le_abs.2 (Or.inl (by rw [segOffset, e]; push_cast; linarith))⟩
    · rcases lt_or_ge u (π / 3) with hr | hr
      · exact absurd (segIndex_eq hl hr) hn
      · have e : segIndex x = n + 1 := segIndex_eq (by push_cast; linarith) (by push_cast; linarith)
        exact ⟨Or.inl ⟨e, by linarith⟩, le_abs.2 (Or.inl (by linarith)),
          le_abs.2 (Or.inr (by rw [segOffset, e]; push_cast; linarith))⟩
  refine ⟨?_, ?_, fun σ => ?_⟩
  · rw [curveParam, segParam_of_half_le hother, segParam_of_half_le hbig]
    rcases hm with ⟨e, hs⟩ | ⟨e, hs⟩ <;> have ho := hother <;> rw [segOffset, e] at ho ⊢ <;>
      push_cast at ho ⊢
    · rw [segDir_add_one, if_pos hs, if_neg (by linarith), neg_neg]
    · rw [if_neg (not_le.2 hs), if_pos (by linarith), show segDir n = -segDir (n - 1) by
        rw [← segDir_add_one, sub_add_cancel], neg_neg]
  · rw [curveAngle, segAngle_of_ge hp (by linarith), segAngle_of_ge hp (by linarith),
      ← eq_add_segOffset x, hu]
    ring
  · rw [curveShift, segCoord_im_eq_zero (by linarith), segCoord_im_eq_zero (by linarith)]

/-! ### Smoothness -/

omit hp in
theorem abs_segParam_lt {n : ℤ} {u : ℝ} (hu : |u| < 1 / 2) : |segParam n u| < 1 := by
  rw [segParam, abs_mul, show |segDir n| = 1 by rcases segDir_eq n with h | h <;> simp [h], one_mul]
  exact abs_strandParam_lt hu

omit hp in
theorem abs_curveParam_le (x : ℝ) : |curveParam x| ≤ 1 := by
  rw [curveParam]
  rcases lt_or_ge |segOffset x| (1 / 2) with h | h
  · exact (abs_segParam_lt h).le
  · rw [segParam, abs_mul, abs_strandParam_of_ge h, mul_one]
    rcases segDir_eq (segIndex x) with e | e <;> simp [e]

omit hp in
theorem segment_near (x : ℝ) :
    ∀ᶠ y in 𝓝 x, |y - segIndex x * (2 * π / 3)| < 2 * π / 3 - 1 / 2 := by
  refine ((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const ?_
  show |x - segIndex x * (2 * π / 3)| < _
  have := abs_segOffset_le x
  rw [segOffset] at this
  linarith [pi_gt_three]

theorem contDiff_curveParam : ContDiff ℝ ∞ curveParam := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  refine (((contDiff_const (c := segDir (segIndex x))).mul (contDiff_strandParam.comp
    (contDiff_id.sub (contDiff_const (c := segIndex x * (2 * π / 3)))))).contDiffAt
    ).congr_of_eventuallyEq ?_
  filter_upwards [segment_near x] with y hy
  exact (curve_eq_segment hp hy).1

theorem contDiff_curveShift (σ : ℝ) : ContDiff ℝ ∞ (curveShift σ p) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set n := segIndex x
  refine ((contDiff_const (c := σ)).mul ((contDiff_const (c := -segDir n)).mul
    ((contDiff_halfHeight (p (segBand n))).comp ((contDiff_const (c := segDir n)).mul
      (contDiff_strandParam.comp (contDiff_id.sub
        (contDiff_const (c := n * (2 * π / 3))))))))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [segment_near x] with y hy
  rw [(curve_eq_segment hp hy).2.2, segCoord, strandCoord_im]
  rfl

theorem contDiff_curveAngle : ContDiff ℝ ∞ (curveAngle p) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set n := segIndex x with hn
  rcases lt_or_ge |segOffset x| (1 / 2) with h | h
  · have hsm : ContDiffAt ℝ ∞ (fun y : ℝ => segParam n (y - n * (2 * π / 3))) x :=
      (contDiff_const.mul (contDiff_strandParam.comp
        (contDiff_id.sub contDiff_const))).contDiffAt
    have hrad : ContDiffAt ℝ ∞ strandRadius (segParam n (x - n * (2 * π / 3))) :=
      contDiffAt_strandRadius (abs_segParam_lt (by rwa [segOffset, ← hn] at h))
    refine (contDiffAt_const.add (((contDiffAt_const.mul (hrad.comp x hsm)).mul
      ((contDiffAt_const.mul (contDiff_twistShare.contDiffAt.comp x hsm)).cos)).div_const 2)
      : ContDiffAt ℝ ∞ (fun y : ℝ => -(n * (2 * π / 3)) + -segDir n *
        strandRadius (segParam n (y - n * (2 * π / 3))) *
        cos (p (segBand n) * π * twistShare (segParam n (y - n * (2 * π / 3)))) / 2) x
      ).congr_of_eventuallyEq ?_
    filter_upwards [segment_near x, ((continuous_id'.sub continuous_const).abs.continuousAt
      ).eventually_lt continuousAt_const h] with y hy hy'
    replace hy' : |y - n * (2 * π / 3)| < 1 / 2 := hy'
    rw [(curve_eq_segment hp hy).2.1, segAngle_of_lt hy', segCoord, strandCoord_re]
  · refine contDiffAt_id.neg.congr_of_eventuallyEq ?_
    filter_upwards [segment_near x, (continuousAt_const (y := (7 / 16 : ℝ))).eventually_lt
      (continuous_id'.sub continuous_const).abs.continuousAt
      (show (7 / 16 : ℝ) < |x - n * (2 * π / 3)| by rw [segOffset, ← hn] at h; linarith)]
      with y hy hy'
    replace hy' : 7 / 16 < |y - n * (2 * π / 3)| := hy'
    rw [(curve_eq_segment hp hy).2.1, segAngle_of_ge hp hy'.le]
    simp only [id]
    ring

/-! ### The curve fills the branch set -/

theorem curvePoint_of_le {σ x : ℝ} {n : ℤ} {u : ℝ} (hx : x = n * (2 * π / 3) + u)
    (hu : |u| ≤ 1 / 2) :
    curvePoint σ p x = bandPoint σ p (segBand n) (-segDir n) (segParam n u) := by
  have hu' : x - n * (2 * π / 3) = u := by rw [hx]; ring
  obtain ⟨ha, hθ, hs⟩ := curve_eq_segment hp (n := n) (x := x) (by
    rw [hu']; linarith [pi_gt_three])
  rw [hu'] at ha hθ
  obtain ⟨k, hk⟩ := exists_bandAngle_segBand n
  have he : Circle.exp (-(n * (2 * π / 3)) + (segCoord p n u).re) =
      Circle.exp (bandAngle (segBand n) + (segCoord p n u).re) :=
    Circle.exp_eq_exp.2 ⟨-k, by rw [hk]; push_cast; ring⟩
  rw [curvePoint, ha, hθ, hs σ, hu', segAngle_of_le hp hu, he]
  rfl

theorem curvePoint_of_ge {σ x : ℝ} (hu : 1 / 2 ≤ |segOffset x|) :
    curvePoint σ p x = outerPoint (Circle.exp (-x)) 0 (curveParam x) 0 := by
  have ha : curveParam x ^ 2 = 1 := by
    rw [← sq_abs, curveParam, segParam, abs_mul, abs_strandParam_of_ge hu, mul_one, sq_abs]
    rcases segDir_eq (segIndex x) with e | e <;> simp [e]
  rw [curvePoint, show curveShift σ p x = 0 by
      rw [curveShift, segCoord_im_eq_zero (by linarith), mul_zero],
    show curveAngle p x = -x by
      rw [curveAngle, segAngle_of_ge hp (by linarith), ← eq_add_segOffset], ha]
  simp

theorem range_curvePoint (σ : ℝ) : range (curvePoint σ p) = branchSet σ p := by
  have hπ := pi_gt_three
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rcases le_or_gt |segOffset x| (1 / 2) with h | h
    · refine Or.inr ⟨segBand (segIndex x), -segDir (segIndex x), curveParam x, ?_,
        abs_le.1 (abs_curveParam_le x), curvePoint_of_le hp (eq_add_segOffset x) h⟩
      rcases segDir_eq (segIndex x) with e | e <;> simp [e]
    · refine Or.inl ⟨-x, curveParam x, ?_, fun i k => ?_, curvePoint_of_ge hp h.le⟩
      · rw [curveParam, segParam_of_half_le h.le]
        split_ifs <;> rcases segDir_eq (segIndex x) with e | e <;> simp [e]
      · obtain ⟨n, hn⟩ : ∃ n : ℤ, -x - bandAngle i + 2 * π * k =
            -(segOffset x + n * (2 * π / 3)) :=
          ⟨segIndex x + (i : ℕ) - 3 * k, by rw [bandAngle, segOffset]; push_cast; ring⟩
        rw [hn, abs_neg]
        rcases lt_trichotomy n 0 with hn' | rfl | hn'
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn'
          exact le_abs.2 (Or.inr (by nlinarith [(segOffset_mem x).2]))
        · simpa using h.le
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
          exact le_abs.2 (Or.inl (by nlinarith [(segOffset_mem x).1]))
  · rintro (⟨t, ε, hε, hout, rfl⟩ | ⟨i, ε, a, hε, ha, rfl⟩)
    · obtain ⟨k, hk⟩ := exists_bandAngle_segBand (segIndex (-t))
      have hu : 1 / 2 ≤ |segOffset (-t)| := by
        have := hout (segBand (segIndex (-t))) k
        rwa [hk, show t - (-((segIndex (-t) : ℝ) * (2 * π / 3)) + 2 * π * k) + 2 * π * k =
          -segOffset (-t) by rw [segOffset]; ring, abs_neg] at this
      have hidx : segIndex (-t + 2 * π) = segIndex (-t) + 3 := by
        refine segIndex_eq ?_ ?_ <;> push_cast <;>
          linarith [(segOffset_mem (-t)).1, (segOffset_mem (-t)).2, eq_add_segOffset (-t)]
      have hoff : segOffset (-t + 2 * π) = segOffset (-t) := by
        rw [segOffset, segOffset, hidx]
        push_cast
        ring
      have hflip : curveParam (-t + 2 * π) = -curveParam (-t) := by
        rw [curveParam, hidx, hoff, segParam, segDir_add_three, neg_mul]
        rfl
      have h1 : curveParam (-t) = 1 ∨ curveParam (-t) = -1 := by
        rw [curveParam, segParam_of_half_le hu]
        split_ifs <;> rcases segDir_eq (segIndex (-t)) with e | e <;> simp [e]
      have key : curveParam (-t) = ε ∨ curveParam (-t + 2 * π) = ε := by
        rw [hflip]
        rcases h1 with e | e <;> rcases hε with rfl | rfl <;> simp [e]
      rcases key with e | e
      · exact ⟨-t, by rw [curvePoint_of_ge hp hu, e, neg_neg]⟩
      · refine ⟨-t + 2 * π, ?_⟩
        rw [curvePoint_of_ge hp (hoff ▸ hu), e, show -(-t + 2 * π) = t - 2 * π by ring,
          Circle.periodic_exp.sub_eq]
    · obtain ⟨n, hn, hd⟩ : ∃ n : ℤ, segBand n = i ∧ -segDir n = ε := by
        have hval : ∀ m : ℤ, (segBand m : ℕ) = ((-m) % 3).toNat := fun m => rfl
        rcases hε with rfl | rfl <;> fin_cases i
        exacts [⟨3, Fin.ext ((hval _).trans rfl), by norm_num [segDir, Int.even_iff]⟩,
          ⟨-1, Fin.ext ((hval _).trans rfl), by norm_num [segDir, Int.even_iff]⟩,
          ⟨1, Fin.ext ((hval _).trans rfl), by norm_num [segDir, Int.even_iff]⟩,
          ⟨0, Fin.ext ((hval _).trans rfl), by norm_num [segDir, Int.even_iff]⟩,
          ⟨2, Fin.ext ((hval _).trans rfl), by norm_num [segDir, Int.even_iff]⟩,
          ⟨-2, Fin.ext ((hval _).trans rfl), by norm_num [segDir, Int.even_iff]⟩]
      have hd1 : segDir n * segDir n = 1 := by rcases segDir_eq n with e | e <;> simp [e]
      obtain ⟨u, hu, hua⟩ : ∃ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), strandParam u = segDir n * a := by
        refine intermediate_value_Icc (by norm_num) contDiff_strandParam.continuous.continuousOn ?_
        rw [strandParam_of_le_neg_half le_rfl, strandParam_of_ge_half le_rfl, mem_Icc]
        rcases segDir_eq n with e | e <;> rw [e] <;> constructor <;> linarith [ha.1, ha.2]
      refine ⟨n * (2 * π / 3) + u, ?_⟩
      rw [curvePoint_of_le hp rfl (abs_le.2 hu), hn, hd, segParam, hua, ← mul_assoc, hd1, one_mul]

end Knot.PretzelCover
