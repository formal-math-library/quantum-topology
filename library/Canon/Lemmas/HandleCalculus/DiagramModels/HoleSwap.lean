/-
The exchange of the two circles of one handle of the standard surface.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.ChordDoubles
import Canon.Lemmas.HandleCalculus.DiagramModels.CrossSwap
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardModel

/-!
# Exchanging the circles of a handle

A hole of the standard surface of genus `g` has two kinds of circles: its boundary circle, and
the doubles of the vertical segments from its upper half to the rim.  A neighbourhood of one of
each kind is a cross, so some homeomorphism of the surface exchanges them and fixes all points
away from them.

## Main results

* `HandleCalculus.DiagramModels.exists_homeomorph_hole_swap`: the homeomorphism.
-/

open Set Filter Function Surface.StandardModel
open Surface (holeCentre holeRadius holeRadius_pos)
open scoped Topology

noncomputable section

namespace HandleCalculus.DiagramModels

variable {g : ℕ}

/-- The boundary circle of the hole `k`, on the standard surface. -/
def holeCircle (g : ℕ) (k : Fin g) : Set (carrier g) :=
  {x | hole g k (x.1 0) (x.1 1) = 0}

/-- The double of the vertical segment from the hole `k` up to the rim, at the offset `d` of the
centre of the hole. -/
def riseCircle (g : ℕ) (k : Fin g) (d : ℝ) : Set (carrier g) :=
  {x | x.1 0 = holeCentre g k + d ∧ 0 ≤ x.1 1}

/-- The distance out of the hole from the point at the offset `d` of its centre in the direction
whose real part is `a`. -/
def exitDist (g : ℕ) (d a : ℝ) : ℝ :=
  -(d * a) + √(d ^ 2 * a ^ 2 + holeRadius g ^ 2 - d ^ 2)

/-- The distance to the rim from the point at the offset `d` of the centre of the hole `k`. -/
def rimDist (g : ℕ) (k : Fin g) (d a : ℝ) : ℝ :=
  -((holeCentre g k + d) * a) +
    √((holeCentre g k + d) ^ 2 * a ^ 2 + 1 - (holeCentre g k + d) ^ 2)

/-- A point inside a round disc about zero is left at the larger root. -/
theorem root_spec {e R a : ℝ} (hR : 0 < R) (he : |e| < R) (ha : |a| ≤ 1) :
    (-(e * a) + √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2)) ^ 2 +
          2 * e * a * (-(e * a) + √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2)) + e ^ 2 = R ^ 2 ∧
      0 < -(e * a) + √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2) + 2 * e * a ∧
      R - |e| ≤ -(e * a) + √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2) ∧
      -(e * a) + √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2) ≤ R + |e| := by
  have he2 : e ^ 2 < R ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos hR])
  have hD : 0 ≤ e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2 := by nlinarith [sq_nonneg (e * a)]
  have hs := Real.sq_sqrt hD
  have hea : |e * a| ≤ |e| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) ha
  obtain ⟨hea1, hea2⟩ := abs_le.1 hea
  have hlt : |e * a| < √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs, mul_pow]
    linarith
  have hsl : R - |e| + e * a ≤ √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 he.le) (sub_nonneg.2 hea2), sq_abs e]
  have hsu : √(e ^ 2 * a ^ 2 + R ^ 2 - e ^ 2) ≤ R := by
    rw [Real.sqrt_le_left hR.le]
    nlinarith [mul_nonneg (sq_nonneg e) (show 0 ≤ 1 - a ^ 2 by nlinarith [sq_abs a, abs_nonneg a])]
  refine ⟨by linear_combination hs, ?_, by linarith, by linarith⟩
  linarith [(abs_lt.1 hlt).1]

/-- A direction leaves the hole at the exit distance, within twice the radius. -/
theorem exitDist_spec (k : Fin g) {d a : ℝ} (hd : |d| < holeRadius g) (ha : |a| ≤ 1) :
    exitDist g d a ^ 2 + 2 * d * a * exitDist g d a + d ^ 2 = holeRadius g ^ 2 ∧
      0 < exitDist g d a + 2 * d * a ∧ 0 < exitDist g d a ∧
      exitDist g d a ≤ 2 * holeRadius g := by
  obtain ⟨h1, h2, h3, h4⟩ := root_spec (e := d) (holeRadius_pos k) hd ha
  exact ⟨h1, h2, by unfold exitDist; linarith, by unfold exitDist; linarith⟩

/-- A direction reaches the rim at the rim distance, beyond twice the radius and at most two. -/
theorem rimDist_spec (k : Fin g) {d a : ℝ} (hd : |d| < holeRadius g) (ha : |a| ≤ 1) :
    rimDist g k d a ^ 2 + 2 * (holeCentre g k + d) * a * rimDist g k d a +
        (holeCentre g k + d) ^ 2 = 1 ∧
      0 < rimDist g k d a + 2 * (holeCentre g k + d) * a ∧
      2 * holeRadius g < rimDist g k d a ∧ rimDist g k d a ≤ 2 := by
  have he : |holeCentre g k + d| < 1 - 2 * holeRadius g :=
    (abs_add_le _ _).trans_lt (by linarith [abs_centre_le k])
  obtain ⟨h1, h2, h3, h4⟩ := root_spec (e := holeCentre g k + d) (R := 1) one_pos
    (by linarith [holeRadius_pos k]) ha
  simp only [one_pow] at h1 h2 h3 h4
  exact ⟨h1, h2, by unfold rimDist; linarith, by unfold rimDist; linarith [holeRadius_pos k]⟩

/-- The distance from the base point in the hole of the point with the coordinates `(u, v)`. -/
def crossDist (g : ℕ) (k : Fin g) (d : ℝ) (p : Circle × Circle) : ℝ :=
  exitDist g d (-(p.1 : ℂ).im) + (rimDist g k d (-(p.1 : ℂ).im) - exitDist g d (-(p.1 : ℂ).im)) *
    ((1 - (p.2 : ℂ).re) / 2)

/-- The place of the point with the coordinates `(u, v)` in the plane: the direction is that of
`u` turned upwards, and the distance goes from the hole to the rim as `v` goes half round. -/
def crossPlace (g : ℕ) (k : Fin g) (d : ℝ) (p : Circle × Circle) : ℂ :=
  ⟨holeCentre g k + d + crossDist g k d p * (-(p.1 : ℂ).im), crossDist g k d p * (p.1 : ℂ).re⟩

/-- The profile over the place of a point of the cross. -/
def crossProfile (g : ℕ) (k : Fin g) (d : ℝ) (p : Circle × Circle) : ℝ :=
  profile g (crossPlace g k d p).re (crossPlace g k d p).im

theorem abs_im_le_one (u : Circle) : |-(u : ℂ).im| ≤ 1 := by
  rw [abs_neg]
  exact (Complex.abs_im_le_norm _).trans (Circle.norm_coe u).le

theorem re_mem_Icc (u : Circle) : -1 ≤ (u : ℂ).re ∧ (u : ℂ).re ≤ 1 :=
  abs_le.1 ((Complex.abs_re_le_norm _).trans (Circle.norm_coe u).le)

section Place

variable (k : Fin g) {d : ℝ} (hd : |d| < holeRadius g)
include hd

/-- The hole's own factor at the place of a point. -/
theorem hole_crossPlace (p : Circle × Circle) :
    hole g k (crossPlace g k d p).re (crossPlace g k d p).im =
      (crossDist g k d p - exitDist g d (-(p.1 : ℂ).im)) *
        (crossDist g k d p + exitDist g d (-(p.1 : ℂ).im) + 2 * d * (-(p.1 : ℂ).im)) := by
  obtain ⟨h1, -, -, -⟩ := exitDist_spec k hd (abs_im_le_one p.1)
  simp only [hole, crossPlace, holeCentre, holeRadius] at h1 ⊢
  linear_combination crossDist g k d p ^ 2 * re_sq_add_im_sq p.1 + h1

/-- The bounds of the distance. -/
theorem crossDist_mem (p : Circle × Circle) :
    exitDist g d (-(p.1 : ℂ).im) ≤ crossDist g k d p ∧
      crossDist g k d p ≤ rimDist g k d (-(p.1 : ℂ).im) ∧
      crossDist g k d p ≤ exitDist g d (-(p.1 : ℂ).im) + (1 - (p.2 : ℂ).re) := by
  obtain ⟨-, -, h2, h3⟩ := rimDist_spec k hd (abs_im_le_one p.1)
  obtain ⟨-, -, h4, h5⟩ := exitDist_spec k hd (abs_im_le_one p.1)
  obtain ⟨v1, v2⟩ := re_mem_Icc p.2
  refine ⟨?_, ?_, ?_⟩ <;> unfold crossDist <;> nlinarith

/-- The factor of the unit disc at the place of a point. -/
theorem disc_crossPlace (p : Circle × Circle) :
    1 - (crossPlace g k d p).re ^ 2 - (crossPlace g k d p).im ^ 2 =
      (rimDist g k d (-(p.1 : ℂ).im) - crossDist g k d p) *
        (rimDist g k d (-(p.1 : ℂ).im) + crossDist g k d p +
          2 * (holeCentre g k + d) * (-(p.1 : ℂ).im)) := by
  obtain ⟨h1, -, -, -⟩ := rimDist_spec k hd (abs_im_le_one p.1)
  simp only [crossPlace]
  linear_combination -h1 - crossDist g k d p ^ 2 * re_sq_add_im_sq p.1

/-- The factors of the other holes are positive on a narrow cross. -/
theorem hole_crossPlace_pos {h : ℝ} (h3 : 2 / 3 ≤ h) (hr : 1 - h ≤ holeRadius g)
    {p : Circle × Circle} (hp : p ∈ circleCross h) {j : Fin g} (hj : j ≠ k) :
    0 < hole g j (crossPlace g k d p).re (crossPlace g k d p).im := by
  obtain ⟨hd1, hd2, hd3⟩ := crossDist_mem k hd p
  obtain ⟨hN, hN', hN0, -⟩ := exitDist_spec k hd (abs_im_le_one p.1)
  have hr0 : 0 < holeRadius g := radius_pos k
  have hsep : 3 * holeRadius g < |holeCentre g k - holeCentre g j| :=
    three_radius_lt_abs_centre_sub (g := g) (Ne.symm hj)
  set Δ := holeCentre g k - holeCentre g j with hΔ
  have hj' : hole g j (crossPlace g k d p).re (crossPlace g k d p).im =
      (Δ + d + crossDist g k d p * (-(p.1 : ℂ).im)) ^ 2 +
        (crossDist g k d p * (p.1 : ℂ).re) ^ 2 - holeRadius g ^ 2 := by
    simp only [hole, crossPlace, hΔ, holeCentre, holeRadius]
    ring
  rw [hj']
  have hs := re_sq_add_im_sq p.1
  rcases hp with hu | hv
  · have hu2 : 4 / 9 ≤ (p.1 : ℂ).re ^ 2 := by nlinarith
    have hΔ2 : 4 * holeRadius g ^ 2 < (Δ + d) ^ 2 := by
      have : 2 * holeRadius g < |Δ + d| := by
        have h4 := abs_sub (Δ + d) d
        rw [add_sub_cancel_right] at h4
        linarith
      nlinarith [sq_abs (Δ + d)]
    have e : (Δ + d + crossDist g k d p * (-(p.1 : ℂ).im)) ^ 2 +
          (crossDist g k d p * (p.1 : ℂ).re) ^ 2 =
        (crossDist g k d p + (Δ + d) * (-(p.1 : ℂ).im)) ^ 2 +
          (Δ + d) ^ 2 * (p.1 : ℂ).re ^ 2 := by
      linear_combination (crossDist g k d p ^ 2 - (Δ + d) ^ 2) * hs
    nlinarith [sq_nonneg (crossDist g k d p + (Δ + d) * (-(p.1 : ℂ).im)),
      mul_le_mul_of_nonneg_left hu2 (sq_nonneg (Δ + d))]
  · set N := exitDist g d (-(p.1 : ℂ).im)
    have hb : |d + N * (-(p.1 : ℂ).im)| ≤ holeRadius g := by
      refine abs_le_of_sq_le_sq ?_ hr0.le
      nlinarith [sq_nonneg (N * (p.1 : ℂ).re)]
    have hb' : |(crossDist g k d p - N) * (-(p.1 : ℂ).im)| ≤ holeRadius g := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hd1)]
      exact (mul_le_of_le_one_right (sub_nonneg.2 hd1) (abs_im_le_one p.1)).trans (by linarith)
    have hfar : holeRadius g < |Δ + d + crossDist g k d p * (-(p.1 : ℂ).im)| := by
      have h4 := abs_sub (Δ + d + crossDist g k d p * (-(p.1 : ℂ).im))
        (d + N * (-(p.1 : ℂ).im) + (crossDist g k d p - N) * (-(p.1 : ℂ).im))
      have h5 := abs_add_le (d + N * (-(p.1 : ℂ).im))
        ((crossDist g k d p - N) * (-(p.1 : ℂ).im))
      rw [show Δ + d + crossDist g k d p * (-(p.1 : ℂ).im) - (d + N * (-(p.1 : ℂ).im) +
        (crossDist g k d p - N) * (-(p.1 : ℂ).im)) = Δ by ring] at h4
      linarith
    nlinarith [sq_nonneg (crossDist g k d p * (p.1 : ℂ).re),
      sq_abs (Δ + d + crossDist g k d p * (-(p.1 : ℂ).im))]

/-- A point of a narrow cross lies over the disc with holes, strictly inside unless its second
coordinate is `1` or `-1`. -/
theorem crossPlace_spec {h : ℝ} (h3 : 2 / 3 ≤ h) (hr : 1 - h ≤ holeRadius g)
    {p : Circle × Circle} (hp : p ∈ circleCross h) :
    0 ≤ crossProfile g k d p ∧ (|(p.2 : ℂ).re| < 1 → 0 < crossProfile g k d p) := by
  obtain ⟨hd1, hd2, hd3⟩ := crossDist_mem k hd p
  obtain ⟨-, hL', hL, -⟩ := rimDist_spec k hd (abs_im_le_one p.1)
  obtain ⟨hN, hN', hN0, -⟩ := exitDist_spec k hd (abs_im_le_one p.1)
  have hr0 : 0 < holeRadius g := radius_pos k
  have hsum : 0 < rimDist g k d (-(p.1 : ℂ).im) + crossDist g k d p +
      2 * (holeCentre g k + d) * (-(p.1 : ℂ).im) := by linarith
  have hsum' : 0 < crossDist g k d p + exitDist g d (-(p.1 : ℂ).im) +
      2 * d * (-(p.1 : ℂ).im) := by linarith
  have hothers := fun j (hj : j ≠ k) => hole_crossPlace_pos k hd h3 hr hp hj
  refine ⟨profile_nonneg_iff.2 ⟨?_, fun j => ?_⟩, fun hv => ?_⟩
  · rw [disc_crossPlace k hd]
    exact mul_nonneg (by linarith) hsum.le
  · rcases eq_or_ne j k with rfl | hj
    · rw [hole_crossPlace j hd]
      exact mul_nonneg (sub_nonneg.2 hd1) hsum'.le
    · exact (hothers j hj).le
  · obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
    have hin : exitDist g d (-(p.1 : ℂ).im) < crossDist g k d p ∧
        crossDist g k d p < rimDist g k d (-(p.1 : ℂ).im) := by
      obtain ⟨-, -, hgL, -⟩ := rimDist_spec k hd (abs_im_le_one p.1)
      obtain ⟨-, -, -, hgN⟩ := exitDist_spec k hd (abs_im_le_one p.1)
      have hgap := sub_pos.2 (hgN.trans_lt hgL)
      unfold crossDist
      constructor <;>
        linarith [mul_pos hgap (sub_pos.2 hv2), mul_pos hgap (sub_pos.2 hv1)]
    rw [crossProfile, profile_eq]
    refine mul_pos ?_ (Finset.prod_pos fun j _ => ?_)
    · rw [disc_crossPlace k hd]
      exact mul_pos (by linarith) hsum
    · rcases eq_or_ne j k with rfl | hj
      · rw [hole_crossPlace j hd]
        exact mul_pos (by linarith) hsum'
      · exact hothers j hj

end Place

/-- The height of a point of the cross. -/
def crossHeight (g : ℕ) (k : Fin g) (d : ℝ) (p : Circle × Circle) : ℝ :=
  if 0 ≤ (p.2 : ℂ).im then √(crossProfile g k d p) else -√(crossProfile g k d p)

theorem continuous_crossPlace (k : Fin g) (d : ℝ) : Continuous (crossPlace g k d) := by
  have h1 : Continuous fun p : Circle × Circle => crossDist g k d p := by
    unfold crossDist rimDist exitDist
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.add (h1.mul (by fun_prop))).prodMk (h1.mul (by fun_prop)))

theorem crossProfile_eq_zero_of_im (k : Fin g) {d : ℝ} (hd : |d| < holeRadius g)
    {p : Circle × Circle} (hp : (p.2 : ℂ).im = 0) :
    crossProfile g k d p = 0 := by
  have hs := re_sq_add_im_sq p.2
  rw [hp] at hs
  rw [crossProfile, profile_eq_zero_iff, disc_crossPlace k hd]
  rcases (sq_eq_one_iff.1 (by linarith : (p.2 : ℂ).re ^ 2 = 1)) with h | h
  · refine .inr ⟨k, ?_⟩
    rw [hole_crossPlace k hd, crossDist, h]
    ring
  · left
    rw [crossDist, h]
    ring

theorem continuous_crossHeight (k : Fin g) {d : ℝ} (hd : |d| < holeRadius g) :
    Continuous (crossHeight g k d) := by
  have h : Continuous fun p => √(crossProfile g k d p) := by
    refine Real.continuous_sqrt.comp ?_
    unfold crossProfile profile
    have h1 := Complex.continuous_re.comp (continuous_crossPlace k d)
    have h2 := Complex.continuous_im.comp (continuous_crossPlace k d)
    simp only [comp_def] at h1 h2
    fun_prop
  refine continuous_if_le continuous_const (by fun_prop) h.continuousOn h.neg.continuousOn
    fun p hp => ?_
  rw [crossProfile_eq_zero_of_im k hd hp.symm]
  simp

/-- The point of the standard surface with the coordinates `(u, v)`, on the points where it
exists. -/
def crossPoint (g : ℕ) (k : Fin g) (d : ℝ) (x₀ : carrier g) (p : Circle × Circle) : carrier g :=
  if hp : 0 ≤ crossProfile g k d p then
    ⟨!₂[(crossPlace g k d p).re, (crossPlace g k d p).im, crossHeight g k d p], by
      show crossHeight g k d p ^ 2 = crossProfile g k d p
      unfold crossHeight
      split_ifs <;> simp [Real.sq_sqrt hp]⟩
  else x₀

/-- The distance of a point of the surface from the base point in the hole, seen in the plane. -/
def baseDist (g : ℕ) (k : Fin g) (d : ℝ) (x : carrier g) : ℝ :=
  √((x.1 0 - (holeCentre g k + d)) ^ 2 + x.1 1 ^ 2)

/-- The real part of the direction from the base point to a point of the surface. -/
def baseCos (g : ℕ) (k : Fin g) (d : ℝ) (x : carrier g) : ℝ :=
  (x.1 0 - (holeCentre g k + d)) / baseDist g k d x

/-- The real part of the first coordinate of a point of the surface. -/
def baseRise (g : ℕ) (k : Fin g) (d : ℝ) (x : carrier g) : ℝ :=
  x.1 1 / baseDist g k d x

/-- The real part of the second coordinate of a point of the surface. -/
def baseLevel (g : ℕ) (k : Fin g) (d : ℝ) (x : carrier g) : ℝ :=
  1 - 2 * ((baseDist g k d x - exitDist g d (baseCos g k d x)) /
    (rimDist g k d (baseCos g k d x) - exitDist g d (baseCos g k d x)))

section Coordinates

variable (k : Fin g) {d : ℝ} (hd : |d| < holeRadius g)
include hd

theorem crossDist_pos (p : Circle × Circle) : 0 < crossDist g k d p :=
  (exitDist_spec k hd (abs_im_le_one p.1)).2.2.1.trans_le (crossDist_mem k hd p).1

/-- The base point is off the surface. -/
theorem baseDist_pos (x : carrier g) : 0 < baseDist g k d x := by
  refine (Real.sqrt_nonneg _).lt_of_ne' fun h0 => ?_
  have e : baseDist g k d x ^ 2 = (x.1 0 - (holeCentre g k + d)) ^ 2 + x.1 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [show baseDist g k d x = 0 from h0] at e
  have e0 : x.1 0 - (holeCentre g k + d) = 0 := by nlinarith [sq_nonneg (x.1 1)]
  have e1 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 0 - (holeCentre g k + d))]
  have hh : 0 ≤ (x.1 0 - holeCentre g k) ^ 2 + x.1 1 ^ 2 - holeRadius g ^ 2 :=
    (profile_nonneg_iff.1 ((x.2 : _ = _) ▸ sq_nonneg (x.1 2))).2 k
  rw [e1, show x.1 0 - holeCentre g k = d by linarith] at hh
  nlinarith [sq_abs d, abs_nonneg d]

/-- The direction has real part at most one. -/
theorem abs_baseCos_le_one (x : carrier g) : |baseCos g k d x| ≤ 1 := by
  rw [baseCos, abs_div, div_le_one (abs_pos.2 (baseDist_pos k hd x).ne'),
    abs_of_pos (baseDist_pos k hd x)]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- The hole's factor at a point of the surface. -/
theorem hole_eq_baseDist (x : carrier g) : hole g k (x.1 0) (x.1 1) =
    (baseDist g k d x - exitDist g d (baseCos g k d x)) *
      (baseDist g k d x + exitDist g d (baseCos g k d x) + 2 * d * baseCos g k d x) := by
  obtain ⟨h1N, -, -, -⟩ := exitDist_spec k hd (abs_baseCos_le_one k hd x)
  have e : baseDist g k d x * baseCos g k d x = x.1 0 - (holeCentre g k + d) :=
    mul_div_cancel₀ _ (baseDist_pos k hd x).ne'
  have e2 : baseDist g k d x ^ 2 = (x.1 0 - (holeCentre g k + d)) ^ 2 + x.1 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  show (x.1 0 - holeCentre g k) ^ 2 + x.1 1 ^ 2 - holeRadius g ^ 2 = _
  linear_combination -e2 + h1N - 2 * d * e

/-- The distance lies between the exit and the rim. -/
theorem baseDist_mem (x : carrier g) :
    exitDist g d (baseCos g k d x) ≤ baseDist g k d x ∧
      baseDist g k d x ≤ rimDist g k d (baseCos g k d x) := by
  have hu := profile_nonneg_iff.1 ((x.2 : _ = _) ▸ sq_nonneg (x.1 2))
  have hpos := baseDist_pos k hd x
  obtain ⟨-, h2N, -, -⟩ := exitDist_spec k hd (abs_baseCos_le_one k hd x)
  obtain ⟨hq, hq', -, -⟩ := rimDist_spec k hd (abs_baseCos_le_one k hd x)
  have e : baseDist g k d x * baseCos g k d x = x.1 0 - (holeCentre g k + d) :=
    mul_div_cancel₀ _ hpos.ne'
  have e2 : baseDist g k d x ^ 2 = (x.1 0 - (holeCentre g k + d)) ^ 2 + x.1 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨nonneg_of_mul_nonneg_left ?_ (show 0 < baseDist g k d x +
    exitDist g d (baseCos g k d x) + 2 * d * baseCos g k d x by linarith) |> sub_nonneg.1, ?_⟩
  · rw [← hole_eq_baseDist k hd x]
    exact hu.2 k
  · refine nonneg_of_mul_nonneg_left ?_ (show 0 < rimDist g k d (baseCos g k d x) +
      baseDist g k d x + 2 * (holeCentre g k + d) * baseCos g k d x by linarith) |> sub_nonneg.1
    linear_combination hu.1 - hq + e2 + 2 * (holeCentre g k + d) * e

/-- The rim is beyond the exit. -/
theorem rimDist_sub_exitDist_pos {a : ℝ} (ha : |a| ≤ 1) :
    0 < rimDist g k d a - exitDist g d a := by
  linarith [(rimDist_spec k hd ha).2.2.1, (exitDist_spec k hd ha).2.2.2]

theorem continuous_baseRise : Continuous (baseRise g k d) :=
  (by fun_prop : Continuous fun x : carrier g => x.1 1).div₀ (by unfold baseDist; fun_prop)
    fun x => (baseDist_pos k hd x).ne'

theorem continuous_baseLevel : Continuous (baseLevel g k d) := by
  have hρ : Continuous (baseDist g k d) := by
    unfold baseDist
    fun_prop
  have ha : Continuous (baseCos g k d) :=
    (by fun_prop : Continuous fun x : carrier g => x.1 0 - (holeCentre g k + d)).div₀ hρ
      fun x => (baseDist_pos k hd x).ne'
  have hN : Continuous fun x : carrier g => exitDist g d (baseCos g k d x) := by
    simp only [exitDist]
    fun_prop
  have hL : Continuous fun x : carrier g => rimDist g k d (baseCos g k d x) := by
    simp only [rimDist]
    fun_prop
  exact continuous_const.sub (continuous_const.mul ((hρ.sub hN).div₀ (hL.sub hN)
    fun x => (rimDist_sub_exitDist_pos k hd (abs_baseCos_le_one k hd x)).ne'))

variable {h : ℝ} (h3 : 2 / 3 ≤ h) (hr : 1 - h ≤ holeRadius g) (x₀ : carrier g)
include h3 hr

theorem crossPoint_val {p : Circle × Circle} (hp : p ∈ circleCross h) :
    (crossPoint g k d x₀ p).1 =
      !₂[(crossPlace g k d p).re, (crossPlace g k d p).im, crossHeight g k d p] := by
  rw [crossPoint, dif_pos (crossPlace_spec k hd h3 hr hp).1]

theorem continuousOn_crossPoint : ContinuousOn (crossPoint g k d x₀) (circleCross h) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 ?_
  have hfun : Continuous fun p : circleCross h =>
      (!₂[(crossPlace g k d p.1).re, (crossPlace g k d p.1).im, crossHeight g k d p.1] :
        EuclideanSpace ℝ (Fin 3)) := by
    have h0 := (Complex.continuous_re.comp (continuous_crossPlace k d)).comp
      (continuous_subtype_val (p := (· ∈ circleCross h)))
    have h1 := (Complex.continuous_im.comp (continuous_crossPlace k d)).comp
      (continuous_subtype_val (p := (· ∈ circleCross h)))
    have h2 := (continuous_crossHeight k hd).comp
      (continuous_subtype_val (p := (· ∈ circleCross h)))
    simp only [comp_def] at h0 h1 h2
    fun_prop
  exact hfun.congr fun p => (crossPoint_val k hd h3 hr x₀ p.2).symm

/-- The coordinates are those of the point. -/
theorem baseRise_baseLevel_crossPoint {p : Circle × Circle} (hp : p ∈ circleCross h) :
    baseRise g k d (crossPoint g k d x₀ p) = (p.1 : ℂ).re ∧
      baseLevel g k d (crossPoint g k d x₀ p) = (p.2 : ℂ).re := by
  have hpos := crossDist_pos k hd p
  have hv := crossPoint_val k hd h3 hr x₀ hp
  have e0 : (crossPoint g k d x₀ p).1 0 = (crossPlace g k d p).re := by rw [hv]; simp
  have e1 : (crossPoint g k d x₀ p).1 1 = (crossPlace g k d p).im := by rw [hv]; simp
  have hρ : baseDist g k d (crossPoint g k d x₀ p) = crossDist g k d p := by
    rw [baseDist, e0, e1, ← sq_eq_sq₀ (Real.sqrt_nonneg _) hpos.le,
      Real.sq_sqrt (by positivity)]
    simp only [crossPlace]
    linear_combination (crossDist g k d p ^ 2) * re_sq_add_im_sq p.1
  constructor
  · rw [baseRise, hρ, e1, crossPlace]
    exact mul_div_cancel_left₀ _ hpos.ne'
  · have he : baseCos g k d (crossPoint g k d x₀ p) = -(p.1 : ℂ).im := by
      rw [baseCos, hρ, e0, crossPlace, add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ hpos.ne'
    rw [baseLevel, hρ, he, crossDist, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (rimDist_sub_exitDist_pos k hd (abs_im_le_one p.1)).ne']
    ring

theorem injOn_crossPoint : InjOn (crossPoint g k d x₀) (circleCross h) := by
  intro p hp q hq he
  have h' := congrArg Subtype.val he
  rw [crossPoint_val k hd h3 hr x₀ hp, crossPoint_val k hd h3 hr x₀ hq] at h'
  have e0 : (crossPlace g k d p).re = (crossPlace g k d q).re := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h'
  have e1 : (crossPlace g k d p).im = (crossPlace g k d q).im := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h'
  have e2 : crossHeight g k d p = crossHeight g k d q := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h'
  obtain ⟨hp1, hp2⟩ := baseRise_baseLevel_crossPoint k hd h3 hr x₀ hp
  obtain ⟨hq1, hq2⟩ := baseRise_baseLevel_crossPoint k hd h3 hr x₀ hq
  rw [he, hq1] at hp1
  rw [he, hq2] at hp2
  have hdist : ∀ p : Circle × Circle, crossDist g k d p ^ 2 =
      ((crossPlace g k d p).re - (holeCentre g k + d)) ^ 2 + (crossPlace g k d p).im ^ 2 :=
    fun p => by
      simp only [crossPlace]
      linear_combination -(crossDist g k d p ^ 2) * re_sq_add_im_sq p.1
  have hd' : crossDist g k d p = crossDist g k d q := by
    rw [← sq_eq_sq₀ (crossDist_pos k hd p).le (crossDist_pos k hd q).le, hdist, hdist, e0, e1]
  have hu : p.1 = q.1 := by
    refine Circle.ext (Complex.ext hp1.symm (mul_left_cancel₀ (crossDist_pos k hd q).ne' ?_))
    simp only [crossPlace, hd'] at e0
    linarith
  refine Prod.ext hu (Circle.ext (Complex.ext hp2.symm ?_))
  have hs := re_sq_add_im_sq p.2
  have hs' := re_sq_add_im_sq q.2
  rw [← hp2] at hs
  rcases eq_or_eq_neg_of_sq_eq_sq _ _
    (show (p.2 : ℂ).im ^ 2 = (q.2 : ℂ).im ^ 2 by linarith) with h4 | h4
  · exact h4
  by_contra hne
  have hqim : (q.2 : ℂ).im ≠ 0 := fun h0 => hne (by rw [h4, h0, neg_zero])
  have hab : |(q.2 : ℂ).re| < 1 := by
    rw [← abs_one, ← sq_lt_sq]
    nlinarith [sq_pos_of_ne_zero hqim]
  have hP := (crossPlace_spec k hd h3 hr hq).2 hab
  have hPeq : crossProfile g k d p = crossProfile g k d q := by
    rw [crossProfile, crossProfile, e0, e1]
  have hsq := Real.sqrt_pos.2 hP
  simp only [crossHeight, hPeq, h4] at e2
  rcases lt_or_gt_of_ne hqim with hn | hn
  · rw [if_pos (by linarith), if_neg (by linarith)] at e2
    linarith
  · rw [if_neg (by linarith), if_pos hn.le] at e2
    linarith

/-- A point of the surface with a coordinate near one is a point of the cross. -/
theorem exists_crossPoint_eq {x : carrier g} (hx : h ≤ baseRise g k d x ∨ h ≤ baseLevel g k d x) :
    ∃ p ∈ circleCross h, crossPoint g k d x₀ p = x ∧
      (p.1 : ℂ).re = baseRise g k d x ∧ (p.2 : ℂ).re = baseLevel g k d x := by
  have hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → (⟨a, b⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    intro a b hab
    rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    linear_combination hab
  have hρ := baseDist_pos k hd x
  obtain ⟨hlo, hhi⟩ := baseDist_mem k hd x
  have hgap := rimDist_sub_exitDist_pos k hd (abs_baseCos_le_one k hd x)
  have hB2 : 0 ≤ 1 - baseLevel g k d x ^ 2 := by
    have ht := div_nonneg (sub_nonneg.2 hlo) hgap.le
    have ht' := (div_le_one hgap).2 (sub_le_sub_right hhi (exitDist g d (baseCos g k d x)))
    rw [baseLevel]
    nlinarith
  have e2 : baseDist g k d x ^ 2 = (x.1 0 - (holeCentre g k + d)) ^ 2 + x.1 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  let u : Circle := ⟨⟨baseRise g k d x, -baseCos g k d x⟩, hn _ _ (by
    simp only [baseRise, baseCos]
    field_simp
    linear_combination -e2)⟩
  let v : Circle := ⟨⟨baseLevel g k d x, if 0 ≤ x.1 2 then √(1 - baseLevel g k d x ^ 2)
      else -√(1 - baseLevel g k d x ^ 2)⟩, hn _ _ (by
    split_ifs <;> simp [Real.sq_sqrt hB2])⟩
  have hp : (u, v) ∈ circleCross h := hx
  have hdist : crossDist g k d (u, v) = baseDist g k d x := by
    show exitDist g d (- -baseCos g k d x) + (rimDist g k d (- -baseCos g k d x) -
      exitDist g d (- -baseCos g k d x)) * ((1 - baseLevel g k d x) / 2) = _
    rw [neg_neg, baseLevel]
    field_simp
    ring
  have h0 : (crossPlace g k d (u, v)).re = x.1 0 := by
    show holeCentre g k + d + crossDist g k d (u, v) * (- -baseCos g k d x) = x.1 0
    rw [hdist, neg_neg, baseCos, mul_div_cancel₀ _ hρ.ne']
    ring
  have h1 : (crossPlace g k d (u, v)).im = x.1 1 := by
    show crossDist g k d (u, v) * baseRise g k d x = x.1 1
    rw [hdist, baseRise, mul_div_cancel₀ _ hρ.ne']
  have h2 : crossHeight g k d (u, v) = x.1 2 := by
    have hP : crossProfile g k d (u, v) = x.1 2 ^ 2 := by
      rw [crossProfile, h0, h1]
      exact (x.2 : _ = _).symm
    rw [crossHeight, hP, Real.sqrt_sq_eq_abs]
    show (if 0 ≤ (if 0 ≤ x.1 2 then √(1 - baseLevel g k d x ^ 2)
        else -√(1 - baseLevel g k d x ^ 2)) then |x.1 2| else -|x.1 2|) = x.1 2
    by_cases hz : 0 ≤ x.1 2
    · rw [if_pos hz, if_pos (Real.sqrt_nonneg _), abs_of_nonneg hz]
    · have hne : (v : ℂ).im ≠ 0 := fun h0' => hz (by
        have := crossProfile_eq_zero_of_im k hd (p := (u, v)) h0'
        rw [hP, sq_eq_zero_iff] at this
        exact this.ge)
      have hlt : -√(1 - baseLevel g k d x ^ 2) < 0 := by
        refine lt_of_le_of_ne (neg_nonpos.2 (Real.sqrt_nonneg _)) fun h0' => hne ?_
        show (if 0 ≤ x.1 2 then √(1 - baseLevel g k d x ^ 2)
          else -√(1 - baseLevel g k d x ^ 2)) = 0
        rw [if_neg hz, h0']
      rw [if_neg hz, if_neg (not_le.2 hlt), abs_of_neg (not_le.1 hz), neg_neg]
  refine ⟨(u, v), hp, Subtype.ext ?_, rfl, rfl⟩
  rw [crossPoint_val k hd h3 hr x₀ hp, h0, h1, h2]
  ext i
  fin_cases i <;> simp

/-- The points of the surface in the cross. -/
theorem image_circleCross : crossPoint g k d x₀ '' circleCross h =
    {x | h ≤ baseRise g k d x ∨ h ≤ baseLevel g k d x} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, hp, rfl⟩
    show h ≤ baseRise g k d _ ∨ h ≤ baseLevel g k d _
    rw [(baseRise_baseLevel_crossPoint k hd h3 hr x₀ hp).1,
      (baseRise_baseLevel_crossPoint k hd h3 hr x₀ hp).2]
    exact hp
  · obtain ⟨p, hp, hpx, -⟩ := exists_crossPoint_eq k hd h3 hr x₀ hx
    exact ⟨p, hp, hpx⟩

/-- The frontier of the cross on the surface comes from its boundary. -/
theorem frontier_image_circleCross_subset : frontier (crossPoint g k d x₀ '' circleCross h) ⊆
    crossPoint g k d x₀ '' {p ∈ circleCross h | (p.1 : ℂ).re ≤ h ∧ (p.2 : ℂ).re ≤ h} := by
  have hA := continuous_baseRise k hd
  have hB := continuous_baseLevel k hd
  intro x hx
  rw [image_circleCross k hd h3 hr x₀] at hx
  obtain ⟨p, hp, rfl, e1, e2⟩ := exists_crossPoint_eq k hd h3 hr x₀
    (((isClosed_le continuous_const hA).union (isClosed_le continuous_const hB)).frontier_subset hx)
  refine mem_image_of_mem _ ⟨hp, ?_, ?_⟩
  · rw [e1]
    by_contra hlt
    exact hx.2 (interior_maximal (fun y (hy : h < baseRise g k d y) => Or.inl hy.le)
      (isOpen_lt continuous_const hA) (not_le.1 hlt))
  · rw [e2]
    by_contra hlt
    exact hx.2 (interior_maximal (fun y (hy : h < baseLevel g k d y) => Or.inr hy.le)
      (isOpen_lt continuous_const hB) (not_le.1 hlt))

/-- The axis `v = 1` of the cross is the boundary circle of the hole. -/
theorem image_holeAxis (h1 : h < 1) :
    crossPoint g k d x₀ '' (univ ×ˢ {1}) = holeCircle g k := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, ⟨-, hp1 : p.2 = 1⟩, rfl⟩
    have hp : p ∈ circleCross h := .inr (by rw [hp1]; simpa using h1.le)
    show hole g k _ _ = 0
    rw [crossPoint_val k hd h3 hr x₀ hp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hole_crossPlace k hd, crossDist, hp1,
      Circle.coe_one, Complex.one_re]
    ring
  · have hρx : baseDist g k d x = exitDist g d (baseCos g k d x) := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ((hole_eq_baseDist k hd x).symm.trans hx)).resolve_right
        ?_)
      linarith [baseDist_pos k hd x, (exitDist_spec k hd (abs_baseCos_le_one k hd x)).2.1]
    have hB1 : baseLevel g k d x = 1 := by simp [baseLevel, hρx]
    obtain ⟨p, -, hpx, -, hpB⟩ :=
      exists_crossPoint_eq k hd h3 hr x₀ (.inr (hB1.ge.trans' h1.le))
    refine ⟨p, ⟨trivial, ?_⟩, hpx⟩
    rw [hB1] at hpB
    have hs := re_sq_add_im_sq p.2
    rw [hpB] at hs
    exact Circle.ext (Complex.ext (by simpa using hpB) (by simpa using hs))

/-- The axis `u = 1` of the cross is the double of the vertical segment. -/
theorem image_riseAxis (h1 : h < 1) :
    crossPoint g k d x₀ '' ({1} ×ˢ univ) = riseCircle g k d := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, ⟨hp1 : p.1 = 1, -⟩, rfl⟩
    have hp : p ∈ circleCross h := .inl (by rw [hp1]; simpa using h1.le)
    show _ = holeCentre g k + d ∧ 0 ≤ _
    rw [crossPoint_val k hd h3 hr x₀ hp]
    simp [crossPlace, hp1, (crossDist_pos k hd p).le]
  · have hρx : baseDist g k d x = x.1 1 := by
      rw [baseDist, show x.1 0 - (holeCentre g k + d) = 0 from sub_eq_zero.2 hx.1]
      simpa using Real.sqrt_sq hx.2
    have hA1 : baseRise g k d x = 1 := by
      rw [baseRise, hρx]
      exact div_self (hρx ▸ (baseDist_pos k hd x).ne')
    obtain ⟨p, -, hpx, hpA, -⟩ :=
      exists_crossPoint_eq k hd h3 hr x₀ (.inl (hA1.ge.trans' h1.le))
    refine ⟨p, ⟨?_, trivial⟩, hpx⟩
    rw [hA1] at hpA
    have hs := re_sq_add_im_sq p.1
    rw [hpA] at hs
    exact Circle.ext (Complex.ext (by simpa using hpA) (by simpa using hs))

omit hr x₀ in
/-- A point of a narrow cross is near the hole, or above it and near the line of the segment. -/
theorem near_of_mem_cross {w : ℝ} (hw : 0 < w) (h1 : h < 1) (hw1 : 8 * (1 - h) < w)
    (hw2 : 16 * (1 - h) < w ^ 2) {x : carrier g}
    (hx : h ≤ baseRise g k d x ∨ h ≤ baseLevel g k d x) (hxw : w ≤ hole g k (x.1 0) (x.1 1)) :
    0 < x.1 1 ∧ |x.1 0 - (holeCentre g k + d)| < w := by
  have hr0 : 0 < holeRadius g := radius_pos k
  have hpos := baseDist_pos k hd x
  have ha := abs_baseCos_le_one k hd x
  obtain ⟨hlo, hhi⟩ := baseDist_mem k hd x
  obtain ⟨-, hN2, hN3, hN4⟩ := exitDist_spec k hd ha
  obtain ⟨-, -, -, hL4⟩ := rimDist_spec k hd ha
  rcases hx with hA | hB
  · have hb : h * baseDist g k d x ≤ x.1 1 := (le_div_iff₀ hpos).1 hA
    refine ⟨by nlinarith, abs_lt_of_sq_lt_sq ?_ hw.le⟩
    have e2 : baseDist g k d x ^ 2 = (x.1 0 - (holeCentre g k + d)) ^ 2 + x.1 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hb2 : (h * baseDist g k d x) ^ 2 ≤ x.1 1 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hpos.le) hb 2
    have h4 : baseDist g k d x ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hpos.le (hhi.trans hL4) 2
    have h22 : (1 - h ^ 2) * baseDist g k d x ^ 2 ≤ 2 * (1 - h) * 2 ^ 2 :=
      mul_le_mul (by nlinarith [sq_nonneg (1 - h)]) h4 (sq_nonneg _) (by linarith)
    rw [mul_pow] at hb2
    linarith
  · have h6 : baseDist g k d x - exitDist g d (baseCos g k d x) ≤ 1 - h := by
      have hgap := rimDist_sub_exitDist_pos k hd ha
      have h7 : (baseDist g k d x - exitDist g d (baseCos g k d x)) /
          (rimDist g k d (baseCos g k d x) - exitDist g d (baseCos g k d x)) ≤ (1 - h) / 2 := by
        rw [baseLevel] at hB
        linarith
      rw [div_le_iff₀ hgap] at h7
      nlinarith
    have h8 : |2 * d * baseCos g k d x| ≤ 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ha).trans ?_
      rw [abs_mul, abs_two]
      linarith [abs_nonneg (holeCentre g k), abs_centre_le k]
    have h9 : (baseDist g k d x - exitDist g d (baseCos g k d x)) *
        (baseDist g k d x + exitDist g d (baseCos g k d x) + 2 * d * baseCos g k d x) ≤
          (1 - h) * 6 :=
      mul_le_mul h6 (by linarith [(abs_le.1 h8).2]) (by linarith) (by linarith)
    linarith [hole_eq_baseDist k hd x]

end Coordinates

/-- The boundary circle of a hole and the double of a vertical segment from it to the rim can be
exchanged by a homeomorphism of the standard surface which fixes every point away from both. -/
theorem exists_homeomorph_hole_swap (k : Fin g) {d : ℝ} (hd : |d| < holeRadius g) {w : ℝ}
    (hw : 0 < w) :
    ∃ σ : carrier g ≃ₜ carrier g, σ '' holeCircle g k = riseCircle g k d ∧
      σ '' riseCircle g k d = holeCircle g k ∧
      ∀ x : carrier g, w ≤ hole g k (x.1 0) (x.1 1) →
        x.1 1 ≤ 0 ∨ w ≤ |x.1 0 - (holeCentre g k + d)| → σ x = x := by
  obtain ⟨h, h1, h3, hr, hw1, hw2⟩ : ∃ h : ℝ, h < 1 ∧ 2 / 3 ≤ h ∧ 1 - h ≤ holeRadius g ∧
      8 * (1 - h) < w ∧ 16 * (1 - h) < w ^ 2 := by
    have hr0 : 0 < holeRadius g := radius_pos k
    refine ⟨1 - min (min (holeRadius g) (1 / 3)) (min (w / 16) (w ^ 2 / 32)), ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < min (min (holeRadius g) (1 / 3)) (min (w / 16) (w ^ 2 / 32)) := by positivity
      linarith
    all_goals
      have ha := min_le_left (min (holeRadius g) (1 / 3)) (min (w / 16) (w ^ 2 / 32))
      have hb := min_le_right (min (holeRadius g) (1 / 3)) (min (w / 16) (w ^ 2 / 32))
      have := min_le_left (holeRadius g) (1 / 3)
      have := min_le_right (holeRadius g) (1 / 3)
      have := min_le_left (w / 16) (w ^ 2 / 32)
      have := min_le_right (w / 16) (w ^ 2 / 32)
      have := pow_pos hw 2
      linarith
  obtain ⟨x₀, hx₀⟩ := (isPathConnected_carrier g).nonempty
  obtain ⟨σ, hs1, hs2, hs3⟩ := exists_homeomorph_cross_swap h1 _
    (continuousOn_crossPoint k hd h3 hr ⟨x₀, hx₀⟩) (injOn_crossPoint k hd h3 hr ⟨x₀, hx₀⟩)
    (frontier_image_circleCross_subset k hd h3 hr ⟨x₀, hx₀⟩)
  have hE := image_holeAxis k hd h3 hr ⟨x₀, hx₀⟩ h1
  have hM := image_riseAxis k hd h3 hr ⟨x₀, hx₀⟩ h1
  refine ⟨σ, by rw [← hE, hs1, hM], by rw [← hM, hs2, hE],
    fun x hxw hxside => hs3 x fun hmem => ?_⟩
  rw [image_circleCross k hd h3 hr] at hmem
  obtain ⟨hy, hn⟩ := near_of_mem_cross k hd h3 hw h1 hw1 hw2 hmem hxw
  rcases hxside with hy' | hy' <;> linarith

end HandleCalculus.DiagramModels

end
