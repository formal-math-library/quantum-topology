/-
The rectangle at the centre of a tetrahedron.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Coupon

/-!
# The coupon at the centre of a tetrahedron

In coordinates that are smooth near the centre of a tetrahedron, a small upright rectangle at the
centre is a square across the tetrahedron, with all properties that the lines of the dual graph
need.

## Main definitions

* `FurtherNotions.DualGraph.rectangle`: the rectangle in the coordinates of the tetrahedron.
* `FurtherNotions.DualGraph.couponRectangle`: the rectangle in the manifold.

## Main results

* `FurtherNotions.DualGraph.inCube_rectangle`: it is seen upright in the cube.
-/

open Set Filter Function RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- The differential of the rectangle. -/
def rectangleRate (r e : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (r • rightStep) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((r / 2 * e) • upStep)

/-- The values of the differential. -/
theorem rectangleRate_apply (r e : ℝ) (v : ℝ × ℝ) :
    rectangleRate r e v = (r * v.1 - r / 2 * e * v.2, r * v.1 + r / 2 * e * v.2,
      -(r * v.1) - r / 2 * e * v.2) := by
  ext <;> simp [rectangleRate, rightStep, upStep] <;> ring

/-- The rectangle of width `4 r` and height `2 r` at the centre of a tetrahedron of sign `e`. -/
def rectangle (r e : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  centre + rectangleRate r e (q - (1 / 2, 1 / 2))

/-- The coordinates of a point of the rectangle. -/
theorem bary_rectangle (r e : ℝ) (q : ℝ × ℝ) :
    bary (rectangle r e q) =
      ![1 / 4 - r * (q.1 - 1 / 2) + r / 2 * e * (q.2 - 1 / 2),
        1 / 4 + r * (q.1 - 1 / 2) - r / 2 * e * (q.2 - 1 / 2),
        1 / 4 + r * (q.1 - 1 / 2) + r / 2 * e * (q.2 - 1 / 2),
        1 / 4 - r * (q.1 - 1 / 2) - r / 2 * e * (q.2 - 1 / 2)] := by
  ext j
  fin_cases j <;> simp [bary_apply, rectangle, centre, rectangleRate_apply] <;> ring

/-- **The rectangle is seen upright in the cube.** -/
theorem inCube_rectangle (ε : ℤˣ) (r : ℝ) (q : ℝ × ℝ) :
    inCube ε (bary (rectangle r ((ε : ℤ) : ℝ) q)) =
      (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0) := by
  rw [bary_rectangle]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> ext <;> simp [inCube] <;> ring

/-- The derivative of the rectangle. -/
theorem hasFDerivAt_rectangle (r e : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (rectangle r e) (rectangleRate r e) q :=
  ((rectangleRate r e).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const _)).const_add _

/-- The rectangle is near the centre. -/
theorem norm_rectangle_sub_le {r e : ℝ} (hr : 0 ≤ r) (he : e = 1 ∨ e = -1) {q : ℝ × ℝ}
    (hq : q ∈ wideSquare) : ‖rectangle r e q - centre‖ ≤ 9 / 4 * r := by
  have h1 := mul_le_mul_of_nonneg_left hq.1.1 hr
  have h2 := mul_le_mul_of_nonneg_left hq.1.2 hr
  have h3 := mul_le_mul_of_nonneg_left hq.2.1 hr
  have h4 := mul_le_mul_of_nonneg_left hq.2.2 hr
  rw [rectangle, add_sub_cancel_left, rectangleRate_apply]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le, Prod.fst_sub, Prod.snd_sub]
  rcases he with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The rectangle lies inside the tetrahedron. -/
theorem rectangle_mem_openCell {r e : ℝ} (hr : 0 < r) (hr9 : r < 1 / 9) (he : e = 1 ∨ e = -1)
    {q : ℝ × ℝ} (hq : q ∈ wideSquare) : rectangle r e q ∈ openCell := fun j => by
  have h1 := mul_le_mul_of_nonneg_left hq.1.1 hr.le
  have h2 := mul_le_mul_of_nonneg_left hq.1.2 hr.le
  have h3 := mul_le_mul_of_nonneg_left hq.2.1 hr.le
  have h4 := mul_le_mul_of_nonneg_left hq.2.2 hr.le
  rw [bary_rectangle]
  rcases he with rfl | rfl <;> fin_cases j <;> simp <;> linarith

/-- The height of a point of the rectangle. -/
theorem height_rectangle (r e : ℝ) (q : ℝ × ℝ) (i : Fin 4) :
    height i (rectangle r e q) = (-1) ^ ((i : ℕ) + 1) * (r * e * (q.2 - 1 / 2)) := by
  rw [height, bary_rectangle]
  simp
  ring

/-- The rectangle is low. -/
theorem height_rectangle_le {r e : ℝ} (hr : 0 ≤ r) (he : e = 1 ∨ e = -1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (i : Fin 4) : height i (rectangle r e q) ≤ r / 2 := by
  have h1 := mul_nonneg hr hq.2.1
  have h2 := mul_le_mul_of_nonneg_left hq.2.2 hr
  rw [height_rectangle]
  rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ ((i : ℕ) + 1) with hp | hp <;>
    rw [hp] <;> linarith

/-- The straight stretches begin in their quarters. -/
theorem inQuarter_rectangle {r e : ℝ} (hr : 0 < r) (he : e = 1 ∨ e = -1) (i : Fin 4) {t : ℝ}
    (ht : 0 ≤ t) : InQuarter i (bary (rectangle r e (legStart e i t))) := by
  have h1 := mul_nonneg hr.le ht
  rw [bary_rectangle]
  rcases he with rfl | rfl <;> fin_cases i <;>
    simp [InQuarter, legStart, legSide, legPlace, Fin.add_def, Fin.rev] <;>
    constructor <;> linarith

/-- The rectangle is seen without distortion of its directions. -/
theorem across_rectangleRate {r e : ℝ} (hr : 0 < r) (he : e = 1 ∨ e = -1) {v : ℝ × ℝ}
    (hv : v ≠ 0) : 0 < v.1 * (shadow (rectangleRate r e v)).1 +
      e * v.2 * (shadow (rectangleRate r e v)).2 := by
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [rectangleRate_apply, shadow_apply]
  have h : 0 < 2 * (v.1 * v.1) + v.2 * v.2 := by
    rcases eq_or_ne v.1 0 with h1 | h1
    · have h2 := mul_self_pos.2 fun h2 : v.2 = 0 => hv (Prod.ext h1 h2)
      nlinarith [mul_self_nonneg v.1]
    · nlinarith [mul_self_pos.2 h1, mul_self_nonneg v.2]
  calc 0 < r * (2 * (v.1 * v.1) + v.2 * v.2) := mul_pos hr h
    _ = r * (2 * (v.1 * v.1) + e * e * (v.2 * v.2)) := by rw [he2, one_mul]
    _ = _ := by ring

/-- The lines may leave the rectangle straight. -/
theorem rectangleRate_mem {r e : ℝ} (hr : 0 < r) (he : e = 1 ∨ e = -1) :
    rectangleRate r e ∈ closeDifferentials e := fun i => by
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hrate : rectangleRate r e (0, legSide e i) = (r / 2) • awayStep i := by
    have h : r / 2 * e * legSide e i = r / 2 * (-1) ^ ((i : ℕ) + 1) := by
      rw [legSide, ← mul_assoc, mul_assoc (r / 2), he2, mul_one]
    rw [rectangleRate_apply]
    simp only [h, awayStep, upStep]
    ext <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hrate, map_smul, Pi.smul_apply, rate_awayStep_self]
    simpa using hr
  · have h1 : ∀ a b c : ℝ × ℝ × ℝ, det3 ((r / 2) • a) b c = r / 2 * det3 a b c := fun a b c => by
      simp [det3]; ring
    rw [hrate, h1, mul_left_comm]
    exact mul_neg_of_pos_of_neg (half_pos hr) (det3_front i)
  · have h1 : det3 (rectangleRate r e (1, 0)) (rectangleRate r e (0, 1)) (faceStep i) =
        r * (r / 2) * e * det3 rightStep upStep (faceStep i) := by
      simp [rectangleRate, det3]
      ring
    rw [h1, det3_rightStep_upStep_faceStep]
    calc 0 < r * r := mul_pos hr hr
      _ = r * r * (e * e) := by rw [he2, mul_one]
      _ = _ := by ring

/-- The rectangle is seen enlarged. -/
theorem mul_norm_le_norm_shadow {r e : ℝ} (hr : 0 ≤ r) (he : e = 1 ∨ e = -1) (v : ℝ × ℝ) :
    r * ‖v‖ ≤ ‖shadow (rectangleRate r e v)‖ := by
  have h : shadow (rectangleRate r e v) = (2 * (r * v.1), e * (r * v.2)) := by
    rw [rectangleRate_apply, shadow_apply]
    ext <;> simp <;> ring
  have he1 : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [h, Prod.norm_def, Prod.norm_def, mul_max_of_nonneg _ _ hr]
  simp only [Real.norm_eq_abs, abs_mul, he1, abs_of_nonneg hr, abs_two, one_mul]
  exact max_le_max (by linarith [mul_nonneg hr (abs_nonneg v.1)]) le_rfl

/-- The rectangle is seen without overlap. -/
theorem shadow_rectangle_injective {r e : ℝ} (hr : 0 < r) (he : e = 1 ∨ e = -1) :
    Injective fun q => shadow (rectangle r e q) := fun q q' h => by
  have h1 := mul_norm_le_norm_shadow hr.le he (q - q')
  have h2 : rectangleRate r e (q - q') = rectangle r e q - rectangle r e q' := by
    simp only [rectangle, map_sub]
    abel
  rw [h2, map_sub, sub_eq_zero.2 h, norm_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hr))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] {T : TriangulationB M}
  {s : T.Simplex 3} {e r ρ : ℝ}

/-- **The coupon at the centre** of a tetrahedron whose coordinates are smooth there. -/
def couponRectangle (he : e = 1 ∨ e = -1) (hr : 0 < r) (hr9 : r < 1 / 9) (hrρ : 9 / 4 * r < ρ)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (cellPoint T s) (Metric.ball centre ρ)) :
    CouponSquare s e :=
  have hcell : ∀ q ∈ wideSquare, rectangle r e q ∈ openCell := fun q hq =>
    rectangle_mem_openCell hr hr9 he hq
  have hc : Continuous (rectangle r e) :=
    continuous_iff_continuousAt.2 fun q => (hasFDerivAt_rectangle r e q).continuousAt
  have hd : ∀ q ∈ wideSquare, HasFDerivAt (cellCoord T s ∘ cellPoint T s ∘ rectangle r e)
      (rectangleRate r e) q := fun q hq =>
    (hasFDerivAt_rectangle r e q).congr_of_eventuallyEq
      (eventually_of_mem ((isOpen_openCell.preimage hc).mem_nhds (hcell q hq)) fun w hw =>
        cellCoord_cellPoint s (openCell_subset hw))
  have hq : ∀ q ∈ wideSquare, cellCoord T s (cellPoint T s (rectangle r e q)) = rectangle r e q :=
    fun q hq => cellCoord_cellPoint s (openCell_subset (hcell q hq))
  have hl : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), legStart e i t ∈ wideSquare := fun i t ht =>
    legStart_mem he i ht
  { square := cellPoint T s ∘ rectangle r e
    threshold := r / 2
    threshold_lt := by linarith
    smooth := by
      refine ⟨rectangle r e ⁻¹' Metric.ball centre ρ, Metric.isOpen_ball.preimage hc,
        fun q hq => ?_, hs.comp (ContDiff.contMDiff ?_).contMDiffOn fun q hq => hq⟩
      · rw [mem_preimage, mem_ball_iff_norm]
        exact (norm_rectangle_sub_le hr.le he hq).trans_lt hrρ
      · exact contDiff_const.add
          ((rectangleRate r e).contDiff.comp (contDiff_id.sub contDiff_const))
    mem_cellInterior := fun q hq => cellPoint_mem_cellInterior s (hcell q hq)
    differentiableAt := fun q hq => (hd q hq).differentiableAt
    across := fun q hq v hv => by
      rw [(hd q (unitSquare_subset_wideSquare hq)).fderiv]
      exact across_rectangleRate hr he hv
    injOn_shadow := fun q h q' h' heq => shadow_rectangle_injective hr he (by
      beta_reduce
      rw [← hq q h, ← hq q' h']
      exact heq)
    height_le := fun q h i => by
      rw [comp_apply, hq q (unitSquare_subset_wideSquare h)]
      exact height_rectangle_le hr.le he h i
    lt_height := fun i t ht => by
      rw [comp_apply, hq _ (hl i t ⟨by linarith [ht.1], ht.2⟩), height_rectangle]
      have h1 := mul_le_mul_of_nonneg_left ht.1 hr.le
      simp only [legStart, legSide]
      rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ ((i : ℕ) + 1) with hp | hp <;>
        rw [hp] <;> linarith
    inQuarter := fun i t ht => by
      rw [comp_apply, hq _ (hl i t ht)]
      exact inQuarter_rectangle hr he i ht.1
    falls := fun i t ht => by
      rw [(hd _ (hl i t ht)).fderiv]
      exact (rectangleRate_mem hr he i).1
    front_up := fun i t ht => by
      rw [(hd _ (hl i t ht)).fderiv]
      exact (rectangleRate_mem hr he i).2.1
    faceStep_front := fun i => by
      rw [(hd _ (hl i 0 ⟨le_rfl, by norm_num⟩)).fderiv]
      exact (rectangleRate_mem hr he i).2.2 }

end FurtherNotions.DualGraph

end
