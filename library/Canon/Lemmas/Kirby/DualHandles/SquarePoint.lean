/-
The inscribed square blended into a concentric circle, by the angle.
-/
import Canon.Lemmas.Kirby.DualHandles.SquareAngle
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Blends of the square and the circle

The inscribed square as a function of its piecewise linear angle, and its combinations with the
circle of radius `4/5` at the same angle.  A combination is a star-shaped curve: a point of it
determines the angle up to turns by its direction alone.

## Main definitions

* `Kirby.DualHandles.squarePt`, `Kirby.DualHandles.blendPt`.

## Main results

* `Kirby.DualHandles.exists_eq_add_of_blendPt_eq_smul`: the angle is given by the direction.
* `Kirby.DualHandles.abs_add_blendPt_le`, `Kirby.DualHandles.one_le_abs_sub_blendPt`: the bounds
  in the diagonal coordinates.
-/

open PolyLink Real

noncomputable section

namespace Kirby.DualHandles

/-- The point of the square at the piecewise linear angle `φ`, a quarter turn on each edge. -/
def squarePt (φ : ℝ) : R3 := edgePt (⌊φ / (π / 2)⌋ * (π / 2)) (Int.fract (φ / (π / 2)))

/-- The combination with weight `a` of the square and the circle of radius `4/5` at one angle. -/
def blendPt (a φ : ℝ) : R3 := (1 - a) • squarePt φ + (4 / 5 * a) • circlePt φ

/-- The coordinate of the blend along the first vertex of its edge. -/
def blendFst (a u : ℝ) : ℝ := (1 - a) * (1 - u) + 4 / 5 * a * cos (u * (π / 2))

/-- The coordinate of the blend along the second vertex of its edge. -/
def blendSnd (a u : ℝ) : ℝ := (1 - a) * u + 4 / 5 * a * sin (u * (π / 2))

/-- The angle by its quarter and the part of the quarter. -/
theorem exists_eq_quarter (φ : ℝ) :
    ∃ (k : ℤ) (u : ℝ), u ∈ Set.Ico 0 1 ∧ φ = k * (π / 2) + u * (π / 2) :=
  ⟨⌊φ / (π / 2)⌋, Int.fract (φ / (π / 2)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by
    rw [← add_mul, Int.floor_add_fract, div_mul_cancel₀ _ (by positivity)]⟩

/-- The square on a closed edge. -/
theorem squarePt_quarter (k : ℤ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    squarePt (k * (π / 2) + u * (π / 2)) = edgePt (k * (π / 2)) u := by
  rw [squarePt, ← add_mul, mul_div_cancel_right₀ _ (by positivity)]
  rcases hu.2.eq_or_lt with rfl | h
  · rw [Int.fract_add_one, Int.fract_intCast, Int.floor_add_one, Int.floor_intCast]
    simp only [edgePt, zero_smul, add_zero, one_smul, add_sub_cancel]
    push_cast
    rw [add_mul, one_mul]
  · rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨hu.1, h⟩, add_zero, Int.fract_intCast_add,
      Int.fract_eq_self.2 ⟨hu.1, h⟩]

/-- The blend in the frame of its edge. -/
theorem blendPt_quarter (a : ℝ) (k : ℤ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    blendPt a (k * (π / 2) + u * (π / 2)) =
      blendFst a u • circlePt (k * (π / 2)) + blendSnd a u • circlePt (k * (π / 2) + π / 2) := by
  rw [blendPt, squarePt_quarter k hu]
  refine PolyLink.ext3 ?_ ?_ ?_ <;>
    simp [edgePt, blendFst, blendSnd, cos_add, sin_add] <;> ring

/-- The first coordinate is positive before the end of the edge. -/
theorem blendFst_pos {a u : ℝ} (ha : a ∈ Set.Icc 0 1) (hu : u ∈ Set.Ico 0 1) :
    0 < blendFst a u := by
  have hc : 0 < cos (u * (π / 2)) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hu.1], by nlinarith [pi_pos, hu.2]⟩
  rcases ha.2.eq_or_lt with rfl | h
  · simp only [blendFst, sub_self, zero_mul, zero_add]
    positivity
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (sub_pos.2 hu.2))
      (mul_nonneg (mul_nonneg (by norm_num) ha.1) hc.le)

/-- The second coordinate is not negative. -/
theorem blendSnd_nonneg {a u : ℝ} (ha : a ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
    0 ≤ blendSnd a u :=
  add_nonneg (mul_nonneg (sub_nonneg.2 ha.2) hu.1) (mul_nonneg (mul_nonneg (by norm_num) ha.1)
    (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hu.1])
      (by nlinarith [pi_pos, hu.2])))

/-- Along an edge the blend turns. -/
theorem blend_cross_pos {a u v : ℝ} (ha : a ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (huv : u < v) :
    0 < blendFst a u * blendSnd a v - blendSnd a u * blendFst a v := by
  have hπ := pi_pos
  set b := u * (π / 2) with hb
  set c := v * (π / 2) with hc
  have hbc : b < c := mul_lt_mul_of_pos_right huv (by positivity)
  have hb0 : 0 ≤ b := mul_nonneg hu.1 (by positivity)
  have hc1 : c ≤ π / 2 := mul_le_of_le_one_left (by positivity) hv.2
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < c - b by linarith) (by linarith)
  have hsb := sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
  have hcb := cos_nonneg_of_mem_Icc (x := b) ⟨by linarith, by linarith⟩
  have h1 : sin b ≤ sin c := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hc1 hbc.le
  have h2 : cos c ≤ cos b := cos_le_cos_of_nonneg_of_le_pi hb0 (by linarith) hbc.le
  have e : blendFst a u * blendSnd a v - blendSnd a u * blendFst a v =
      (1 - a) ^ 2 * (v - u) + 4 / 5 * (1 - a) * a * ((1 - u) * (sin c - sin b) +
        u * (cos b - cos c) + (v - u) * (cos b + sin b)) + 16 / 25 * a ^ 2 * sin (c - b) := by
    rw [sin_sub]
    simp only [blendFst, blendSnd, ← hb, ← hc]
    ring
  rw [e]
  have hm : 0 ≤ 4 / 5 * (1 - a) * a * ((1 - u) * (sin c - sin b) +
      u * (cos b - cos c) + (v - u) * (cos b + sin b)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 ha.2)) ha.1)
      (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1))
        (mul_nonneg hu.1 (sub_nonneg.2 h2)))
        (mul_nonneg (sub_nonneg.2 huv.le) (add_nonneg hcb hsb)))
  have hl : 0 ≤ (1 - a) ^ 2 * (v - u) := mul_nonneg (sq_nonneg _) (sub_nonneg.2 huv.le)
  rcases ha.1.eq_or_lt with rfl | h
  · simp only [sub_zero, one_pow, one_mul] at *
    norm_num
    linarith
  · linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16 / 25) (pow_pos h 2)) hs]

/-- **The direction gives the angle.**  Two points of a blend in one direction are at angles that
differ by whole turns. -/
theorem exists_eq_add_of_blendPt_eq_smul {a : ℝ} (ha : a ∈ Set.Icc 0 1) {φ ψ c : ℝ} (hc : 0 < c)
    (h : blendPt a φ = c • blendPt a ψ) : ∃ m : ℤ, φ = ψ + m * (2 * π) := by
  obtain ⟨k, u, hu, rfl⟩ := exists_eq_quarter φ
  obtain ⟨l, v, hv, rfl⟩ := exists_eq_quarter ψ
  have hu' := Set.Ico_subset_Icc_self hu
  have hv' := Set.Ico_subset_Icc_self hv
  rw [blendPt_quarter a k hu', blendPt_quarter a l hv'] at h
  set f := blendFst a u
  set g := blendSnd a u
  set f' := blendFst a v
  set g' := blendSnd a v
  have hf : 0 < f := blendFst_pos ha hu
  have hf' : 0 < f' := blendFst_pos ha hv
  have hg : 0 ≤ g := blendSnd_nonneg ha hu'
  have hg' : 0 ≤ g' := blendSnd_nonneg ha hv'
  have h0 := congrArg (fun p : R3 => p 0) h
  have h1 := congrArg (fun p : R3 => p 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one,
    cos_add_pi_div_two, sin_add_pi_div_two] at h0 h1
  set α := (k : ℝ) * (π / 2) with hα
  set β := (l : ℝ) * (π / 2) with hβ
  -- the equation in the frame of the first edge
  have e1 : f = c * (f' * cos (β - α) - g' * sin (β - α)) := by
    rw [cos_sub, sin_sub]
    linear_combination cos α * h0 + sin α * h1 - f * sin_sq_add_cos_sq α
  have e2 : g = c * (f' * sin (β - α) + g' * cos (β - α)) := by
    rw [cos_sub, sin_sub]
    linear_combination (-sin α) * h0 + cos α * h1 - g * sin_sq_add_cos_sq α
  obtain ⟨j, r, hr, hj⟩ : ∃ j r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ∧ l - k = 4 * j + r :=
    ⟨(l - k) / 4, (l - k) % 4, by omega, by omega⟩
  have hd : β - α = r * (π / 2) + j * (2 * π) := by
    have : ((l : ℝ) - k) = 4 * j + r := by exact_mod_cast hj
    rw [hα, hβ]
    linear_combination (π / 2) * this
  rw [hd, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at e1 e2
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [Int.cast_zero, zero_mul, cos_zero, sin_zero, mul_one, mul_zero, sub_zero,
      zero_add] at e1 e2
    have hcross : f * g' - g * f' = 0 := by rw [e1, e2]; ring
    rcases lt_trichotomy u v with huv | rfl | huv
    · linarith [blend_cross_pos ha hu' hv' huv]
    · refine ⟨-j, ?_⟩
      push_cast
      linear_combination -hd
    · linarith [blend_cross_pos ha hv' hu' huv]
  · simp only [Int.cast_one, one_mul, cos_pi_div_two, sin_pi_div_two, mul_one, mul_zero,
      zero_sub] at e1
    nlinarith
  · simp only [show ((2 : ℤ) : ℝ) * (π / 2) = π by push_cast; ring, cos_pi, sin_pi, mul_zero,
      sub_zero] at e1
    nlinarith
  · simp only [show ((3 : ℤ) : ℝ) * (π / 2) = π + π / 2 by push_cast; ring, cos_add_pi_div_two,
      sin_add_pi_div_two, cos_pi, sin_pi, neg_zero, mul_zero] at e2
    nlinarith

/-- The diagonal coordinates of a point of the frame. -/
theorem sq_add_sub_frame (α f g : ℝ) :
    ((f • circlePt α + g • circlePt (α + π / 2)) 0 +
        (f • circlePt α + g • circlePt (α + π / 2)) 1) ^ 2 +
      ((f • circlePt α + g • circlePt (α + π / 2)) 1 -
        (f • circlePt α + g • circlePt (α + π / 2)) 0) ^ 2 = 2 * (f ^ 2 + g ^ 2) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one,
    cos_add_pi_div_two, sin_add_pi_div_two]
  linear_combination (2 * (f ^ 2 + g ^ 2)) * sin_sq_add_cos_sq α

/-- The diagonal coordinates of the circle are at most `√2`. -/
theorem abs_cos_add_sin_le (φ : ℝ) :
    |cos φ + sin φ| ≤ 71 / 50 ∧ |sin φ - cos φ| ≤ 71 / 50 := by
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (cos φ + sin φ), sq_nonneg (sin φ - cos φ)]

/-- The coordinates of the start of a quarter. -/
theorem cos_sin_quarter (k : ℤ) :
    (cos (k * (π / 2)) = 1 ∧ sin (k * (π / 2)) = 0) ∨
      (cos (k * (π / 2)) = 0 ∧ sin (k * (π / 2)) = 1) ∨
      (cos (k * (π / 2)) = -1 ∧ sin (k * (π / 2)) = 0) ∨
      (cos (k * (π / 2)) = 0 ∧ sin (k * (π / 2)) = -1) := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ∧ k = 4 * j + r :=
    ⟨k / 4, k % 4, by omega, by omega⟩
  rw [show ((4 * j + r : ℤ) : ℝ) * (π / 2) = r * (π / 2) + j * (2 * π) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rcases hr with rfl | rfl | rfl | rfl
  · simp
  · simp
  · rw [show ((2 : ℤ) : ℝ) * (π / 2) = π by push_cast; ring]
    simp
  · rw [show ((3 : ℤ) : ℝ) * (π / 2) = π + π / 2 by push_cast; ring, cos_add_pi_div_two,
      sin_add_pi_div_two]
    simp

/-- The diagonal coordinates of a blend are at most `142/125`. -/
theorem abs_add_blendPt_le {a : ℝ} (ha : a ∈ Set.Icc 0 1) (φ : ℝ) :
    |blendPt a φ 0 + blendPt a φ 1| ≤ 142 / 125 ∧ |blendPt a φ 1 - blendPt a φ 0| ≤ 142 / 125 := by
  obtain ⟨k, u, hu, rfl⟩ := exists_eq_quarter φ
  have hsq : |squarePt (k * (π / 2) + u * (π / 2)) 0 + squarePt (k * (π / 2) + u * (π / 2)) 1| ≤ 1 ∧
      |squarePt (k * (π / 2) + u * (π / 2)) 1 - squarePt (k * (π / 2) + u * (π / 2)) 0| ≤ 1 := by
    rw [squarePt_quarter k (Set.Ico_subset_Icc_self hu)]
    simp only [edgePt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero,
      circlePt_one, cos_add_pi_div_two, sin_add_pi_div_two]
    rcases cos_sin_quarter k with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      (rw [e, e']; constructor <;> rw [abs_le] <;> constructor <;> linarith [hu.1, hu.2])
  have hci := abs_cos_add_sin_le (k * (π / 2) + u * (π / 2))
  simp only [blendPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one]
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hsq.imp abs_le.1 abs_le.1
  obtain ⟨⟨h3, h3'⟩, h4, h4'⟩ := hci.imp abs_le.1 abs_le.1
  have ha0 := ha.1
  have ha1 := sub_nonneg.2 ha.2
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left h1 ha1, mul_le_mul_of_nonneg_left h1' ha1,
      mul_le_mul_of_nonneg_left h2 ha1, mul_le_mul_of_nonneg_left h2' ha1,
      mul_le_mul_of_nonneg_left h3 ha0, mul_le_mul_of_nonneg_left h3' ha0,
      mul_le_mul_of_nonneg_left h4 ha0, mul_le_mul_of_nonneg_left h4' ha0]

/-- Where the first diagonal coordinate of a blend vanishes the other is at least one. -/
theorem one_le_abs_sub_blendPt {a : ℝ} (ha : a ∈ Set.Icc 0 1) {φ : ℝ}
    (h : blendPt a φ 0 + blendPt a φ 1 = 0) : 1 ≤ |blendPt a φ 1 - blendPt a φ 0| := by
  obtain ⟨k, u, hu, rfl⟩ := exists_eq_quarter φ
  have hu' := Set.Ico_subset_Icc_self hu
  rw [blendPt_quarter a k hu'] at h ⊢
  set f := blendFst a u with hf
  set g := blendSnd a u with hg
  have hfg : f = g := by
    have hf0 : 0 < f := blendFst_pos ha hu
    have hg0 : 0 ≤ g := blendSnd_nonneg ha hu'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one,
      cos_add_pi_div_two, sin_add_pi_div_two] at h
    rcases cos_sin_quarter k with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rw [e, e'] at h <;> nlinarith
  have hhalf : u = 1 / 2 := by
    have h0 := blend_cross_pos (a := a) (u := u) (v := 1 / 2) ha hu' (by norm_num)
    have h0' := blend_cross_pos (a := a) (u := 1 / 2) (v := u) ha (by norm_num) hu'
    have e : blendFst a (1 / 2) = blendSnd a (1 / 2) := by
      rw [blendFst, blendSnd, show 1 / 2 * (π / 2) = π / 4 by ring, cos_pi_div_four,
        sin_pi_div_four]
      ring
    rcases lt_trichotomy u (1 / 2) with hlt | heq | hlt
    · have := h0 hlt
      rw [← hf, ← hg, hfg, e] at this
      linarith
    · exact heq
    · have := h0' hlt
      rw [← hf, ← hg, hfg, e] at this
      linarith
  have hfv : 1 / 2 ≤ f := by
    rw [hf, blendFst, hhalf, show 1 / 2 * (π / 2) = π / 4 by ring, cos_pi_div_four]
    have h2 : (7 / 5 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 ha.1, ha.1]
  have e := sq_add_sub_frame (k * (π / 2)) f g
  rw [h, hfg] at e
  rw [hfg]
  rw [← one_le_sq_iff_one_le_abs]
  nlinarith

end Kirby.DualHandles

end
