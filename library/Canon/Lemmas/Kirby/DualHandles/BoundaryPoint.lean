/-
The boundary of the ring in the pole chart, and boosts of it.
-/
import Canon.Lemmas.Kirby.DualHandles.Handle
import Canon.Lemmas.Kirby.DualHandles.SphereExtension
import Canon.Lemmas.Kirby.DualHandles.Squeeze

/-!
# The boundary of the ring in the pole chart

A boundary point of the ring has coordinates `(u, polePoint 1 q)` off the circle `a = 1`.  The
lower half `lowPoint` is the unit disc of this chart, and a boost is a dilation of it.

## Main results

* `Kirby.DualHandles.boost_polePoint`, `Kirby.DualHandles.lowPoint_eq_ringPoint`.
* `Kirby.DualHandles.RingMap.sq_add_sq_eq_one`: self-maps keep the boundary.
* `Kirby.DualHandles.norm_ringPoint_eq_one`: the upper boundary is in the sphere.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Kirby.DualHandles

/-- The squares of the coordinates of a point of the unit sphere in the chart. -/
theorem sq_add_sq_polePoint (y : ℂ) :
    (polePoint 1 y).1 ^ 2 + ‖(polePoint 1 y).2‖ ^ 2 = 1 := by
  rw [← ballRadius_sq, ballRadius_polePoint zero_le_one, one_pow]

/-- The chart gives boundary points of the ring. -/
theorem mem_coordRing_polePoint {u : ℂ} (hu : ‖u‖ = 1) (y : ℂ) :
    (u, polePoint 1 y) ∈ coordRing :=
  ⟨hu, (sq_add_sq_polePoint y).le⟩

/-- The points of the chart are smooth in the chart coordinate. -/
theorem contDiff_polePoint_one : ContDiff ℝ ∞ (polePoint 1) := by
  have h : ContDiff ℝ ∞ fun y : ℂ => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have hne : ∀ y : ℂ, ‖y‖ ^ 2 + 1 ≠ 0 := fun y => by positivity
  exact ((contDiff_const.mul (h.sub contDiff_const)).div (h.add contDiff_const) hne).prodMk
    ((contDiff_const.div (h.add contDiff_const) hne).smul contDiff_id)

/-- The chart coordinate inside the disc gives the lower half. -/
theorem polePoint_fst_nonpos {y : ℂ} (hy : ‖y‖ ≤ 1) : (polePoint 1 y).1 ≤ 0 := by
  have h : 0 < ‖y‖ ^ 2 + 1 := by positivity
  show 1 * (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) ≤ 0
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg y]) h.le

/-- The centre of the chart is the circle `a = -1`. -/
theorem polePoint_zero : polePoint 1 0 = (-1, 0) := by simp [polePoint]

/-- A boost dilates the chart. -/
theorem boost_polePoint {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) (u y : ℂ) :
    boost l (u, polePoint 1 y) = (u, polePoint 1 (((1 + l) / (1 - l)) • y)) := by
  have hl1 : (0 : ℝ) < 1 - l := by linarith [hl.2]
  have hl2 : (0 : ℝ) < 1 + l := by linarith [hl.1]
  have ht : 0 < ‖y‖ ^ 2 + 1 := by positivity
  set D := (1 + l) ^ 2 * ‖y‖ ^ 2 + (1 - l) ^ 2 with hDdef
  have hD : 0 < D := by positivity
  have hden : boostDenom l (u, polePoint 1 y) = D / (‖y‖ ^ 2 + 1) := by
    show 1 + 2 * l * (polePoint 1 y).1 + l ^ 2 * ((polePoint 1 y).1 ^ 2 +
      ‖(polePoint 1 y).2‖ ^ 2) = _
    rw [sq_add_sq_polePoint, hDdef]
    simp only [polePoint, one_mul]
    field_simp
    ring
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show ((1 + l ^ 2) * (polePoint 1 y).1 + l * (1 + ((polePoint 1 y).1 ^ 2 +
      ‖(polePoint 1 y).2‖ ^ 2))) / boostDenom l (u, polePoint 1 y) = _
    rw [sq_add_sq_polePoint, hden]
    simp only [polePoint, one_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
    rw [hDdef]
    field_simp
    ring
  · show ((1 - l ^ 2) / boostDenom l (u, polePoint 1 y)) • (polePoint 1 y).2 = _
    rw [hden]
    simp only [polePoint, mul_one, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      smul_smul]
    congr 1
    rw [hDdef]
    field_simp
    ring

/-- The lower half is the unit disc of the chart. -/
theorem lowPoint_eq_ringPoint {q : ℂ × ℂ} (h : ‖q.1‖ = 1) :
    lowPoint q = ringPoint (q.1, polePoint 1 q.2) := by
  have ht : 0 < ‖q.2‖ ^ 2 + 1 := by positivity
  have hI : (polePoint 1 q.2).1 ∈ Ioo (-3 : ℝ) 3 :=
    height_mem_Ioo_of_mem_coordRing (mem_coordRing_polePoint h q.2)
  have hrad : rad (polePoint 1 q.2).1 = lowRad (‖q.2‖ ^ 2) := by
    simp only [polePoint, rad, lowRad, one_mul]
    rw [div_eq_div_iff ?_ (by positivity)]
    · field_simp
      ring
    · have := hI.2
      simp only [polePoint, one_mul] at this
      linarith
  have hw := norm_wPart_lowPoint h
  rw [norm_zPart_lowPoint h, ← hrad, cap_rad hI] at hw
  have h0 : 0 ≤ ‖q.2‖ ^ 2 := sq_nonneg _
  simp only [lowPoint, ringPoint, polePoint, mul_one] at hw hrad ⊢
  rw [hrad]
  congr 2
  rcases eq_or_ne q.2 0 with hq | hq
  · simp [hq]
  rw [smul_smul]
  congr 1
  have hsq := sq_add_sq_polePoint q.2
  simp only [polePoint, one_mul, mul_one] at hsq
  rw [wPart_toR4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    show 1 - (1 * (‖q.2‖ ^ 2 - 1) / (‖q.2‖ ^ 2 + 1)) ^ 2 =
      (2 / (‖q.2‖ ^ 2 + 1)) ^ 2 * ‖q.2‖ ^ 2 by field_simp; ring, ← mul_assoc] at hw
  have hw' := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hq)) hw
  rw [← mul_pow] at hw'
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (width_pos hI).le (by positivity))).1
    (by simpa [polePoint] using hw')

/-- The interior of the ring in coordinates. -/
theorem ringPoint_mem_interior_iff {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing) :
    ringPoint c ∈ interior solidRing ↔ c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 < 1 := by
  have hI := height_mem_Ioo_of_mem_coordRing hc
  rw [mem_interior_ring_iff, norm_zPart_ringPoint hc.1 hI, cap_rad hI, ringPoint, wPart_toR4,
    norm_smul, Real.norm_of_nonneg (width_pos hI).le, mul_pow,
    mul_lt_mul_iff_right₀ (pow_pos (width_pos hI) 2)]
  exact lt_sub_iff_add_lt'

/-- A self-map of the ring keeps the boundary. -/
theorem RingMap.sq_add_sq_eq_one (Φ : RingMap) {c : ℂ × ℝ × ℂ} (hc : c ∈ coordRing)
    (h : c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 = 1) :
    (ringCoord (Φ (ringPoint c))).2.1 ^ 2 + ‖(ringCoord (Φ (ringPoint c))).2.2‖ ^ 2 = 1 := by
  have hx := ringPoint_mem_ring hc
  have hc' := ringCoord_mem_coordRing (Φ.mapsTo hx)
  refine le_antisymm hc'.2 (not_lt.1 fun hlt => ?_)
  have h' := (ringPoint_mem_interior_iff hc').2 hlt
  rw [ringPoint_ringCoord (zPart_ne_zero (Φ.mapsTo hx)), Φ.mem_interior_iff hx,
    ringPoint_mem_interior_iff hc] at h'
  linarith

/-- The boundary points of positive height are in the sphere. -/
theorem norm_ringPoint_eq_one {c : ℂ × ℝ × ℂ} (hu : ‖c.1‖ = 1)
    (h : c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 = 1) (ha : 0 ≤ c.2.1) : ‖ringPoint c‖ = 1 := by
  have hI := height_mem_Ioo_of_mem_coordRing (show c ∈ coordRing from ⟨hu, h.le⟩)
  have hw : ‖wPart (ringPoint c)‖ ^ 2 = cap (rad c.2.1) := by
    rw [cap_rad hI, ringPoint, wPart_toR4, norm_smul, Real.norm_of_nonneg (width_pos hI).le,
      mul_pow, show 1 - c.2.1 ^ 2 = ‖c.2.2‖ ^ 2 by linarith]
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq, hw,
    norm_zPart_ringPoint hu hI, cap_eq ((half_le_rad_iff hI.2).2 ha)]
  ring

/-- A point of the sphere where `1/2 < r` has positive height. -/
theorem height_pos_of_half_lt {x : EuclideanSpace ℝ (Fin 4)} (hr : 1 / 2 < ‖zPart x‖) :
    0 < (ringCoord x).2.1 :=
  div_pos (by linarith) (by linarith)

/-- A boost of nonnegative parameter keeps the height positive where it is. -/
theorem height_boost_boundary_pos {l : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 1) {c : ℂ × ℝ × ℂ}
    (hc : c ∈ coordRing) (h : c.2.1 ^ 2 + ‖c.2.2‖ ^ 2 = 1) :
    0 < (boost l c).2.1 ↔ 0 < c.2.1 + 2 * l / (1 + l ^ 2) := by
  have hD := boostDenom_pos hl hc
  show 0 < ((1 + l ^ 2) * c.2.1 + l * (1 + (c.2.1 ^ 2 + ‖c.2.2‖ ^ 2))) / boostDenom l c ↔ _
  rw [h, div_pos_iff_of_pos_right hD, show (1 + l ^ 2) * c.2.1 + l * (1 + 1) =
    (c.2.1 + 2 * l / (1 + l ^ 2)) * (1 + l ^ 2) by field_simp; ring]
  exact mul_pos_iff_of_pos_right (by positivity)

end Kirby.DualHandles

end
