/-
The pages around the unit circle of `ℝ³` in the coordinates of the ring.
-/
import Canon.Lemmas.Kirby.DualHandles.Ring
import Canon.Lemmas.Kirby.DualHandles.SphereExtension
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.PLAlexander.Plane

/-!
# The pages around the unit circle

`ℝ³` goes into the 3-sphere by the inverse stereographic projection with the coordinates in the
order `(2, 3, 0, 1)`, so that the unit circle of the plane `z = 0` is `z = 0` in `ℂ²` and lies
outside the ring.  The page of angle `τ` is the cap through the circle whose points are given by
the point `h` of the flat disc (the page `τ = 0`) that has the same coordinate `w`.  In the chart
of the sphere from the pole the radial map `flatOfPole` turns the chart coordinate into `h`.

## Main results

* `Kirby.DualHandles.ringSphere_mem_solidRing`: points away from the circle lie in the ring.
* `Kirby.DualHandles.ringSphere_pagePoint_flatOfPole`: the pages in the coordinates of the ring.
* `Kirby.DualHandles.le_norm_ringCoord_of_le`: radius `3/5` is outside the chart disc of radius
  `13/10`.
-/

open PolyLink Real
open scoped ComplexConjugate

noncomputable section

namespace Kirby.DualHandles

/-- The horizontal coordinates of a point. -/
def horiz (X : R3) : ℂ := ⟨X 0, X 1⟩

/-- The point of the sphere of a point of space, the circle being `z = 0`. -/
def ringSphere (X : R3) : EuclideanSpace ℝ (Fin 4) :=
  toR4 (⟨2 * X 2 / (‖X‖ ^ 2 + 1), (‖X‖ ^ 2 - 1) / (‖X‖ ^ 2 + 1)⟩,
    (2 / (‖X‖ ^ 2 + 1)) • horiz X)

/-- The map is the inverse stereographic projection with reordered coordinates. -/
theorem ringSphere_eq_stereoInv (X : R3) :
    ringSphere X =
      toR4 (⟨(Knot.stereoInv X : EuclideanSpace ℝ (Fin 4)) 2,
          (Knot.stereoInv X : EuclideanSpace ℝ (Fin 4)) 3⟩,
        ⟨(Knot.stereoInv X : EuclideanSpace ℝ (Fin 4)) 0,
          (Knot.stereoInv X : EuclideanSpace ℝ (Fin 4)) 1⟩) := by
  rw [ringSphere, Knot.stereoInv_apply]
  congr 2
  apply Complex.ext <;> simp only [horiz, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- The square of the norm of a point by its horizontal and vertical parts. -/
theorem norm_sq_eq_horiz (X : R3) : ‖X‖ ^ 2 = ‖horiz X‖ ^ 2 + X 2 ^ 2 := by
  rw [Knot.norm_sq_eq_sum_three, Complex.sq_norm, Complex.normSq_apply, horiz]
  ring

/-- The squares of the two coordinates of a point of the sphere add up to one. -/
theorem norm_sq_parts_ringSphere (X : R3) :
    ‖zPart (ringSphere X)‖ ^ 2 + ‖wPart (ringSphere X)‖ ^ 2 = 1 := by
  have h : (0 : ℝ) < ‖X‖ ^ 2 + 1 := by positivity
  simp only [ringSphere, zPart_toR4, wPart_toR4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm (⟨_, _⟩ : ℂ), Complex.normSq_apply]
  field_simp
  rw [norm_sq_eq_horiz X, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The images are unit vectors. -/
theorem norm_ringSphere (X : R3) : ‖ringSphere X‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq]
  exact norm_sq_parts_ringSphere X

/-- A point with `16 ρ² ≤ 3 (‖X‖² + 1)²` has radius at least one half. -/
theorem half_le_norm_zPart {X : R3} (h : 16 * ‖horiz X‖ ^ 2 ≤ 3 * (‖X‖ ^ 2 + 1) ^ 2) :
    1 / 2 ≤ ‖zPart (ringSphere X)‖ := by
  have hN : (0 : ℝ) < ‖X‖ ^ 2 + 1 := by positivity
  have hw : ‖wPart (ringSphere X)‖ ^ 2 ≤ 3 / 4 := by
    rw [ringSphere, wPart_toR4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [norm_sq_parts_ringSphere X, norm_nonneg (zPart (ringSphere X))]

/-- Points inside the inner cylinder, outside the outer one, or high or low go into the ring. -/
theorem ringSphere_mem_solidRing {X : R3}
    (h : ‖horiz X‖ ^ 2 ≤ 4 / 25 ∨ 121 / 25 ≤ ‖horiz X‖ ^ 2 ∨ 16 / 25 ≤ X 2 ^ 2) :
    ringSphere X ∈ solidRing := by
  refine (mem_ring_iff_of_half_le (half_le_norm_zPart ?_)).2 (norm_ringSphere X).le
  have e := norm_sq_eq_horiz X
  have hz := sq_nonneg (X 2)
  have hh := sq_nonneg ‖horiz X‖
  rcases h with h | h | h
  · nlinarith [sq_nonneg (‖X‖ ^ 2)]
  · nlinarith [sq_nonneg (‖horiz X‖ ^ 2 - 3)]
  · nlinarith [sq_nonneg (‖horiz X‖ ^ 2 - 1027 / 1000),
      mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ ‖horiz X‖ ^ 2 + 41 / 25)
        (by linarith : ‖horiz X‖ ^ 2 + 41 / 25 ≤ ‖X‖ ^ 2 + 1)]

/-! ### Pages -/

/-- The denominator of the page map. -/
def pageDen (τ n : ℝ) : ℝ := 1 + n + (1 - n) * cos τ

/-- The point of the page of angle `τ` over the point `h` of the flat disc. -/
def pagePoint (τ : ℝ) (h : ℂ) : R3 :=
  !₂[(2 / pageDen τ (‖h‖ ^ 2)) * h.re, (2 / pageDen τ (‖h‖ ^ 2)) * h.im,
    (1 - ‖h‖ ^ 2) * sin τ / pageDen τ (‖h‖ ^ 2)]

/-- The direction of the first complex coordinate on the page of angle `τ`. -/
def pageDir (τ : ℝ) : ℂ := ⟨sin τ, -cos τ⟩

/-- The direction of a page is a unit. -/
theorem norm_pageDir (τ : ℝ) : ‖pageDir τ‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply, pageDir]
  linear_combination sin_sq_add_cos_sq τ

/-- The denominator is positive inside the disc for angles less than a quarter turn. -/
theorem pageDen_pos {τ n : ℝ} (hτ : 0 ≤ cos τ) (hn0 : 0 ≤ n) (hn : n ≤ 1) :
    0 < pageDen τ n := by
  have := mul_nonneg (sub_nonneg.2 hn) hτ
  unfold pageDen
  linarith

/-- The sphere point of a point of a page. -/
theorem ringSphere_pagePoint {τ : ℝ} {h : ℂ} (hτ : 0 ≤ cos τ) (hh : ‖h‖ ≤ 1) :
    ringSphere (pagePoint τ h) =
      toR4 (((1 - ‖h‖ ^ 2) / (1 + ‖h‖ ^ 2)) • pageDir τ, (2 / (1 + ‖h‖ ^ 2)) • h) := by
  have hn0 := sq_nonneg ‖h‖
  have hD := pageDen_pos hτ hn0 (by nlinarith [norm_nonneg h])
  have hN : ‖pagePoint τ h‖ ^ 2 + 1 =
      2 * (1 + ‖h‖ ^ 2) / pageDen τ (‖h‖ ^ 2) := by
    have e : ‖h‖ ^ 2 = h.re * h.re + h.im * h.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [Knot.norm_sq_eq_sum_three]
    simp only [pagePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    unfold pageDen
    linear_combination ((1 - ‖h‖ ^ 2) ^ 2) * sin_sq_add_cos_sq τ - 4 * e
  rw [ringSphere, hN, show ‖pagePoint τ h‖ ^ 2 - 1 =
    2 * (1 + ‖h‖ ^ 2) / pageDen τ (‖h‖ ^ 2) - 2 by linarith]
  congr 2
  · apply Complex.ext
    · simp only [pageDir, Complex.smul_re, smul_eq_mul, pagePoint, Matrix.cons_val]
      field_simp
    · simp only [pageDir, Complex.smul_im, smul_eq_mul]
      field_simp
      unfold pageDen
      ring
  · apply Complex.ext <;>
      simp only [horiz, pagePoint, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> field_simp

/-- The flat point of a chart point. -/
def flatOfPole (y : ℂ) : ℂ := (√(3 / (4 * ‖y‖ ^ 2 + 5)) / ‖y‖) • y

/-- The chart point of a flat point. -/
def poleOfFlat (h : ℂ) : ℂ := (√((3 / ‖h‖ ^ 2 - 5) / 4) / ‖h‖) • h

/-- The norm of a flat point. -/
theorem norm_sq_flatOfPole {y : ℂ} (hy : y ≠ 0) :
    ‖flatOfPole y‖ ^ 2 = 3 / (4 * ‖y‖ ^ 2 + 5) := by
  rw [flatOfPole, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy)), sq_sqrt (by positivity)]

/-- The flat point inverts the chart point. -/
theorem flatOfPole_poleOfFlat {h : ℂ} (h0 : h ≠ 0) (h1 : 5 * ‖h‖ ^ 2 < 3) :
    flatOfPole (poleOfFlat h) = h := by
  have hn : 0 < ‖h‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have hq : 0 < (3 / ‖h‖ ^ 2 - 5) / 4 := by
    have : 5 < 3 / ‖h‖ ^ 2 := by rwa [lt_div_iff₀ hn]
    linarith
  have hnorm : ‖poleOfFlat h‖ = √((3 / ‖h‖ ^ 2 - 5) / 4) := by
    rw [poleOfFlat, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
  rw [flatOfPole, hnorm, poleOfFlat, smul_smul, sq_sqrt hq.le,
    show 3 / (4 * ((3 / ‖h‖ ^ 2 - 5) / 4) + 5) = ‖h‖ ^ 2 by field_simp; ring,
    sqrt_sq (norm_nonneg h), div_mul_div_comm, mul_comm ‖h‖ (√_), div_self, one_smul]
  exact mul_ne_zero (Real.sqrt_ne_zero'.2 hq) (norm_ne_zero_iff.2 h0)

/-- **The pages in the coordinates of the ring**: the page of angle `τ` at the flat point of `y`
has the coordinates of the point over `pageDir τ` with chart coordinate `y`. -/
theorem ringSphere_pagePoint_flatOfPole {τ : ℝ} {y : ℂ} (hτ : 0 ≤ cos τ) (hy : 1 ≤ ‖y‖) :
    ringSphere (pagePoint τ (flatOfPole y)) = ringPoint (pageDir τ, polePoint 1 y) := by
  set q := ‖y‖ ^ 2 with hq
  have hy0 : 0 < ‖y‖ := by linarith
  have hq1 : 1 ≤ q := by nlinarith
  have hn : ‖flatOfPole y‖ ^ 2 = 3 / (4 * q + 5) := norm_sq_flatOfPole (norm_pos_iff.1 hy0)
  have hle : ‖flatOfPole y‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), hn, div_le_one (by positivity)]
    linarith
  have ha : (q - 1) / (q + 1) ∈ Set.Ioo (-3 : ℝ) 3 := by
    constructor
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  have ha0 : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by positivity)
  rw [ringSphere_pagePoint hτ hle, ringPoint, hn]
  simp only [polePoint, ← hq, one_mul, mul_one]
  have hrad : rad ((q - 1) / (q + 1)) = (1 - 3 / (4 * q + 5)) / (1 + 3 / (4 * q + 5)) := by
    have h3 : 0 < 2 * (3 - (q - 1) / (q + 1)) := by linarith [ha.2]
    rw [rad, div_eq_div_iff h3.ne' (by positivity)]
    field_simp
    ring
  have hwid : width ((q - 1) / (q + 1)) * (2 / (q + 1)) =
      2 / (1 + 3 / (4 * q + 5)) * (√(3 / (4 * q + 5)) / ‖y‖) := by
    have hcap := cap_rad ha
    rw [cap_eq ((half_le_rad_iff ha.2).2 ha0), hrad] at hcap
    refine (sq_eq_sq₀ (mul_nonneg (width_pos ha).le (by positivity)) (by positivity)).1 ?_
    have e : 1 - ((q - 1) / (q + 1)) ^ 2 = (2 / (q + 1)) ^ 2 * q := by
      field_simp
      ring
    rw [e] at hcap
    rw [mul_pow, mul_pow, div_pow (√_), sq_sqrt (by positivity), ← hq]
    have h2 : width ((q - 1) / (q + 1)) ^ 2 * (2 / (q + 1)) ^ 2 =
        (1 - ((1 - 3 / (4 * q + 5)) / (1 + 3 / (4 * q + 5))) ^ 2) / q := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [h2]
    field_simp
    ring
  congr 2
  · rw [hrad]
  · rw [flatOfPole, ← hq, smul_smul, smul_smul, hwid]

/-! ### The support of a slide -/

/-- Radius at least `3/5` on the sphere means outside the chart disc of radius `13/10`. -/
theorem le_norm_ringCoord_of_le {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1)
    (h : 3 / 5 ≤ ‖zPart x‖) :
    13 / 10 * (ballRadius (ringCoord x).2 - (ringCoord x).2.1) ≤ ‖(ringCoord x).2.2‖ := by
  set r := ‖zPart x‖ with hr
  have hr1 : r ≤ 1 := by
    rw [← hx, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_sq_eq x]
    nlinarith [sq_nonneg ‖wPart x‖]
  have hI : height r ∈ Set.Ioo (-3 : ℝ) 3 := height_mem (by linarith)
  have hcap := cap_rad hI
  rw [rad_height (by linarith), cap_eq (by linarith)] at hcap
  have hw : ‖(ringCoord x).2.2‖ ^ 2 = 1 - height r ^ 2 := by
    show ‖(width (height r))⁻¹ • wPart x‖ ^ 2 = _
    have h2 : ‖wPart x‖ ^ 2 = 1 - r ^ 2 := by
      have := norm_sq_eq x
      rw [hx] at this
      linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (width_pos hI).le, mul_pow, h2, hcap, inv_pow,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (width_pos hI).ne'), one_mul]
  have hball : ballRadius (ringCoord x).2 = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (ballRadius_nonneg _) two_ne_zero, ballRadius_sq, hw]
    show height r ^ 2 + (1 - height r ^ 2) = 1
    ring
  rw [hball, ← abs_of_nonneg (norm_nonneg (ringCoord x).2.2)]
  refine (le_abs_self _).trans (sq_le_sq.1 ?_)
  show (13 / 10 * (1 - height r)) ^ 2 ≤ _
  rw [hw]
  have ha : 1 / 4 + 1 / 100 ≤ height r := by
    rw [height, le_div_iff₀ (by linarith)]
    linarith
  have ha1 : height r ≤ 1 := by
    rw [height, div_le_one (by linarith)]
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha)]

end Kirby.DualHandles
