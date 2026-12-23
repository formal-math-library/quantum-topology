/-
Rounding off a corner at the centre of a chart.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Rounding off a corner

A path that runs into the centre of a chart along one half of an axis and leaves it along one half
of the other axis has a corner there.  It is rounded off by moving each point of the closed square
`|re z| + |im z| ≤ 1` towards the side of the square in the quadrant of the two half axes; this
does not move the other points.

* `FurtherNotions.LoopClass.corner ε₁ ε₂`, `FurtherNotions.LoopClass.side ε₁ ε₂`: the two half axes in the
  quadrant with the signs `ε₁`, `ε₂`, and the side of the square in that quadrant.
* `FurtherNotions.LoopClass.bendPlane ε₁ ε₂`: the map of the plane; it carries the part of the corner
  in the square bijectively onto the side.
* `FurtherNotions.LoopClass.bend e ε₁ ε₂`: the map of the space, in the chart `e`.
-/

open Set Topology MarkedSurface

namespace FurtherNotions.LoopClass

/-- The sum of the absolute values of the real and the imaginary part. -/
def norm₁ (z : ℂ) : ℝ := |z.re| + |z.im|

/-- The two half axes that bound the quadrant with the signs `ε₁`, `ε₂`. -/
def corner (ε₁ ε₂ : ℝ) : Set ℂ := {z | (z.im = 0 ∧ 0 ≤ ε₁ * z.re) ∨ (z.re = 0 ∧ 0 ≤ ε₂ * z.im)}

/-- The side of the square `|re z| + |im z| = 1` in the quadrant with the signs `ε₁`, `ε₂`. -/
def side (ε₁ ε₂ : ℝ) : Set ℂ := {z | norm₁ z = 1 ∧ 0 ≤ ε₁ * z.re ∧ 0 ≤ ε₂ * z.im}

/-- The points of the square `|re z| + |im z| ≤ 1` are moved in the direction of the quadrant with
the signs `ε₁`, `ε₂`, the other points stay. -/
noncomputable def bendPlane (ε₁ ε₂ : ℝ) (z : ℂ) : ℂ :=
  z + max 0 (1 - norm₁ z) • (⟨ε₁ / 2, ε₂ / 2⟩ : ℂ)

/-- The sum of the absolute values is continuous. -/
theorem continuous_norm₁ : Continuous norm₁ :=
  (continuous_abs.comp Complex.continuous_re).add (continuous_abs.comp Complex.continuous_im)

/-- Rounding off a corner of the plane is continuous. -/
theorem continuous_bendPlane (ε₁ ε₂ : ℝ) : Continuous (bendPlane ε₁ ε₂) :=
  continuous_id.add ((continuous_const.max (continuous_const.sub continuous_norm₁)).smul
    continuous_const)

variable {ε₁ ε₂ : ℝ}

/-- The bend moves the real part of `z` by half of `1 - |re z| - |im z|`, if this is positive, in
the direction of the first sign. -/
theorem bendPlane_re (z : ℂ) :
    (bendPlane ε₁ ε₂ z).re = z.re + max 0 (1 - norm₁ z) * (ε₁ / 2) := by
  simp [bendPlane]

/-- The bend moves the imaginary part of `z` by half of `1 - |re z| - |im z|`, if this is positive,
in the direction of the second sign. -/
theorem bendPlane_im (z : ℂ) :
    (bendPlane ε₁ ε₂ z).im = z.im + max 0 (1 - norm₁ z) * (ε₂ / 2) := by
  simp [bendPlane]

/-- The points outside the open square are not moved. -/
theorem bendPlane_of_le {z : ℂ} (hz : 1 ≤ norm₁ z) : bendPlane ε₁ ε₂ z = z := by
  simp [bendPlane, hz]

/-- The points of the square stay in the square. -/
theorem norm₁_bendPlane_le (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) {z : ℂ} (hz : norm₁ z ≤ 1) :
    norm₁ (bendPlane ε₁ ε₂ z) ≤ 1 := by
  have h0 : 0 ≤ 1 - norm₁ z := by linarith
  have h3 := abs_add_le z.re ((1 - norm₁ z) * (ε₁ / 2))
  have h4 := abs_add_le z.im ((1 - norm₁ z) * (ε₂ / 2))
  have h5 : |(1 - norm₁ z) * (ε₁ / 2)| = (1 - norm₁ z) / 2 := by
    rw [abs_mul, abs_div, h₁, abs_of_nonneg h0, abs_two]
    ring
  have h6 : |(1 - norm₁ z) * (ε₂ / 2)| = (1 - norm₁ z) / 2 := by
    rw [abs_mul, abs_div, h₂, abs_of_nonneg h0, abs_two]
    ring
  have h7 : norm₁ (bendPlane ε₁ ε₂ z) =
      |z.re + (1 - norm₁ z) * (ε₁ / 2)| + |z.im + (1 - norm₁ z) * (ε₂ / 2)| := by
    rw [norm₁, bendPlane_re, bendPlane_im, max_eq_right h0]
  have h8 : norm₁ z = |z.re| + |z.im| := rfl
  rw [h7]
  linarith

/-- The difference of the coordinates, measured with the signs of the quadrant, is kept. -/
theorem sub_bendPlane (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) (z : ℂ) :
    ε₁ * (bendPlane ε₁ ε₂ z).re - ε₂ * (bendPlane ε₁ ε₂ z).im = ε₁ * z.re - ε₂ * z.im := by
  have h3 : ε₁ * ε₁ = 1 := by rw [← abs_mul_abs_self, h₁, one_mul]
  have h4 : ε₂ * ε₂ = 1 := by rw [← abs_mul_abs_self, h₂, one_mul]
  rw [bendPlane_re, bendPlane_im]
  linear_combination max 0 (1 - norm₁ z) / 2 * h3 - max 0 (1 - norm₁ z) / 2 * h4

/-- A point of the corner is determined by the difference of its coordinates. -/
theorem eq_of_mem_corner (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) {z w : ℂ} (hz : z ∈ corner ε₁ ε₂)
    (hw : w ∈ corner ε₁ ε₂) (h : ε₁ * z.re - ε₂ * z.im = ε₁ * w.re - ε₂ * w.im) : z = w := by
  have h3 : ε₁ ≠ 0 := fun h => by simp [h] at h₁
  have h4 : ε₂ ≠ 0 := fun h => by simp [h] at h₂
  rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;> rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩ <;>
    simp only [hz1, hw1, mul_zero] at h
  · exact Complex.ext (mul_left_cancel₀ h3 (by linarith)) (hz1.trans hw1.symm)
  · have h5 : ε₁ * z.re = 0 := by linarith
    have h6 : ε₂ * w.im = 0 := by linarith
    exact Complex.ext (((mul_eq_zero.1 h5).resolve_left h3).trans hw1.symm)
      (hz1.trans ((mul_eq_zero.1 h6).resolve_left h4).symm)
  · have h5 : ε₁ * w.re = 0 := by linarith
    have h6 : ε₂ * z.im = 0 := by linarith
    exact Complex.ext (hz1.trans ((mul_eq_zero.1 h5).resolve_left h3).symm)
      (((mul_eq_zero.1 h6).resolve_left h4).trans hw1.symm)
  · exact Complex.ext (hz1.trans hw1.symm) (mul_left_cancel₀ h4 (by linarith))

/-- The part of the corner in the square is carried into the side. -/
theorem bendPlane_mem_side (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) {z : ℂ} (hz : z ∈ corner ε₁ ε₂)
    (hz1 : norm₁ z ≤ 1) : bendPlane ε₁ ε₂ z ∈ side ε₁ ε₂ := by
  have h3 : ε₁ * ε₁ = 1 := by rw [← abs_mul_abs_self, h₁, one_mul]
  have h4 : ε₂ * ε₂ = 1 := by rw [← abs_mul_abs_self, h₂, one_mul]
  have h0 : 0 ≤ 1 - norm₁ z := by linarith
  have h5 : ε₁ * (bendPlane ε₁ ε₂ z).re = ε₁ * z.re + (1 - norm₁ z) / 2 := by
    rw [bendPlane_re, max_eq_right h0]
    linear_combination (1 - norm₁ z) / 2 * h3
  have h6 : ε₂ * (bendPlane ε₁ ε₂ z).im = ε₂ * z.im + (1 - norm₁ z) / 2 := by
    rw [bendPlane_im, max_eq_right h0]
    linear_combination (1 - norm₁ z) / 2 * h4
  have h7 : norm₁ (bendPlane ε₁ ε₂ z) =
      |ε₁ * (bendPlane ε₁ ε₂ z).re| + |ε₂ * (bendPlane ε₁ ε₂ z).im| := by
    rw [abs_mul, abs_mul, h₁, h₂, one_mul, one_mul, norm₁]
  have h8 : norm₁ z = |ε₁ * z.re| + |ε₂ * z.im| := by
    rw [abs_mul, abs_mul, h₁, h₂, one_mul, one_mul, norm₁]
  have h9 : 0 ≤ ε₁ * z.re ∧ 0 ≤ ε₂ * z.im := by
    rcases hz with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  have h10 : (ε₁ * z.re) * (ε₂ * z.im) = 0 := by
    rcases hz with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h]
  rw [abs_of_nonneg h9.1, abs_of_nonneg h9.2] at h8
  refine ⟨?_, by rw [h5]; linarith [h9.1], by rw [h6]; linarith [h9.2]⟩
  rw [h7, h5, h6, abs_of_nonneg (by linarith [h9.1]), abs_of_nonneg (by linarith [h9.2])]
  linarith

/-- A point of the side is determined by the difference of its coordinates. -/
theorem eq_of_mem_side (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) {z w : ℂ} (hz : z ∈ side ε₁ ε₂)
    (hw : w ∈ side ε₁ ε₂) (h : ε₁ * z.re - ε₂ * z.im = ε₁ * w.re - ε₂ * w.im) : z = w := by
  have h3 : ε₁ ≠ 0 := fun h => by simp [h] at h₁
  have h4 : ε₂ ≠ 0 := fun h => by simp [h] at h₂
  have key : ∀ v ∈ side ε₁ ε₂, ε₁ * v.re + ε₂ * v.im = 1 := by
    rintro v ⟨hv, hv1, hv2⟩
    have h8 : norm₁ v = |ε₁ * v.re| + |ε₂ * v.im| := by
      rw [abs_mul, abs_mul, h₁, h₂, one_mul, one_mul, norm₁]
    rwa [abs_of_nonneg hv1, abs_of_nonneg hv2, hv, eq_comm] at h8
  have h5 := key z hz
  have h6 := key w hw
  exact Complex.ext (mul_left_cancel₀ h3 (by linarith)) (mul_left_cancel₀ h4 (by linarith))

/-- Every point of the side comes from a point of the corner in the square. -/
theorem exists_mem_corner_of_mem_side (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) {w : ℂ}
    (hw : w ∈ side ε₁ ε₂) : ∃ z ∈ corner ε₁ ε₂, norm₁ z ≤ 1 ∧ bendPlane ε₁ ε₂ z = w := by
  have h3 : ε₁ * ε₁ = 1 := by rw [← abs_mul_abs_self, h₁, one_mul]
  have h4 : ε₂ * ε₂ = 1 := by rw [← abs_mul_abs_self, h₂, one_mul]
  obtain ⟨hw0, hw1, hw2⟩ := hw
  have h8 : norm₁ w = |ε₁ * w.re| + |ε₂ * w.im| := by
    rw [abs_mul, abs_mul, h₁, h₂, one_mul, one_mul, norm₁]
  rw [abs_of_nonneg hw1, abs_of_nonneg hw2, hw0] at h8
  obtain ⟨z, hz, hz1, hzd⟩ : ∃ z ∈ corner ε₁ ε₂, norm₁ z ≤ 1 ∧
      ε₁ * z.re - ε₂ * z.im = ε₁ * w.re - ε₂ * w.im := by
    rcases le_total (ε₂ * w.im) (ε₁ * w.re) with h | h
    · refine ⟨⟨ε₁ * (ε₁ * w.re - ε₂ * w.im), 0⟩, Or.inl ⟨rfl, ?_⟩, ?_, ?_⟩
      · rw [← mul_assoc, h3, one_mul]
        linarith
      · rw [norm₁, abs_mul, h₁, one_mul, abs_zero, add_zero, abs_of_nonneg (by linarith)]
        linarith
      · rw [← mul_assoc, h3, one_mul, mul_zero, sub_zero]
    · refine ⟨⟨0, ε₂ * (ε₂ * w.im - ε₁ * w.re)⟩, Or.inr ⟨rfl, ?_⟩, ?_, ?_⟩
      · rw [← mul_assoc, h4, one_mul]
        linarith
      · rw [norm₁, abs_mul, h₂, one_mul, abs_zero, zero_add, abs_of_nonneg (by linarith)]
        linarith
      · rw [← mul_assoc, h4, one_mul, mul_zero, zero_sub, neg_sub]
  exact ⟨z, hz, hz1, eq_of_mem_side h₁ h₂ (bendPlane_mem_side h₁ h₂ hz hz1) ⟨hw0, hw1, hw2⟩
    ((sub_bendPlane h₁ h₂ z).trans hzd)⟩

/-- The part of the corner in the square is carried into the side injectively. -/
theorem eq_of_bendPlane_eq (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) {z w : ℂ} (hz : z ∈ corner ε₁ ε₂)
    (hw : w ∈ corner ε₁ ε₂) (h : bendPlane ε₁ ε₂ z = bendPlane ε₁ ε₂ w) : z = w :=
  eq_of_mem_corner h₁ h₂ hz hw (by rw [← sub_bendPlane h₁ h₂ z, h, sub_bendPlane h₁ h₂ w])

/-- Opposite sides of the square are disjoint. -/
theorem disjoint_side_neg (ε₁ ε₂ : ℝ) (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) :
    Disjoint (side ε₁ ε₂) (side (-ε₁) (-ε₂)) := by
  have h3 : ε₁ ≠ 0 := fun h => by simp [h] at h₁
  have h4 : ε₂ ≠ 0 := fun h => by simp [h] at h₂
  refine disjoint_left.2 ?_
  rintro z ⟨hz, hz1, hz2⟩ ⟨-, hz3, hz4⟩
  have h5 : ε₁ * z.re = 0 := by linarith
  have h6 : ε₂ * z.im = 0 := by linarith
  rw [norm₁, (mul_eq_zero.1 h5).resolve_left h3, (mul_eq_zero.1 h6).resolve_left h4] at hz
  simp at hz

/-! ### In a chart -/

variable {S : Type*} [TopologicalSpace S] {e : OpenPartialHomeomorph S ℂ}

/-- The closed square of the chart `e`. -/
def closedSquare (e : OpenPartialHomeomorph S ℂ) : Set S := {x | x ∈ e.source ∧ norm₁ (e x) ≤ 1}

open Classical in
/-- Rounding off a corner in the chart `e`; points outside the chart stay. -/
noncomputable def bend (e : OpenPartialHomeomorph S ℂ) (ε₁ ε₂ : ℝ) (x : S) : S :=
  if x ∈ e.source then e.symm (bendPlane ε₁ ε₂ (e x)) else x

/-- The closed square of a chart is compact, if it lies in the target. -/
theorem isCompact_closedSquare (he : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target) :
    IsCompact (closedSquare e) := by
  have h1 : closedSquare e = e.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    ext x
    constructor
    · rintro ⟨hx, hx1⟩
      exact ⟨e x, hx1, e.left_inv hx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (he hz), by rw [e.right_inv (he hz)]; exact hz⟩
  rw [h1]
  refine IsCompact.image_of_continuousOn ?_ (e.continuousOn_symm.mono he)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_norm₁ continuous_const) ?_
  refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1) |>.subset fun z hz => ?_
  exact mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans hz)

/-- A point outside the closed square is not moved. -/
theorem bend_of_notMem {x : S} (hx : x ∉ closedSquare e) : bend e ε₁ ε₂ x = x := by
  by_cases hxe : x ∈ e.source
  · have h1 : 1 ≤ norm₁ (e x) := by
      by_contra hcon
      exact hx ⟨hxe, (not_le.1 hcon).le⟩
    rw [bend, if_pos hxe, bendPlane_of_le h1, e.left_inv hxe]
  · rw [bend, if_neg hxe]

/-- In the chart, a point of the closed square is moved as in the plane. -/
theorem apply_bend (he : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target) (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1)
    {x : S} (hx : x ∈ closedSquare e) : bend e ε₁ ε₂ x ∈ closedSquare e ∧
      e (bend e ε₁ ε₂ x) = bendPlane ε₁ ε₂ (e x) := by
  have h3 := norm₁_bendPlane_le h₁ h₂ hx.2
  have h4 : e (bend e ε₁ ε₂ x) = bendPlane ε₁ ε₂ (e x) := by
    rw [bend, if_pos hx.1, e.right_inv (he h3)]
  refine ⟨⟨?_, h4 ▸ h3⟩, h4⟩
  rw [bend, if_pos hx.1]
  exact e.map_target (he h3)

/-- Rounding off a corner is continuous. -/
theorem continuous_bend [T2Space S] (he : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target)
    (h₁ : |ε₁| = 1) (h₂ : |ε₂| = 1) : Continuous (bend e ε₁ ε₂) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ e.source
  · have h3 : ContinuousAt (fun y => e.symm (bendPlane ε₁ ε₂ (e y))) x := by
      refine ContinuousAt.comp (g := e.symm) (f := fun y => bendPlane ε₁ ε₂ (e y)) ?_
        ((continuous_bendPlane ε₁ ε₂).continuousAt.comp (e.continuousAt hx))
      refine e.continuousAt_symm ?_
      by_cases h4 : norm₁ (e x) ≤ 1
      · exact he (norm₁_bendPlane_le h₁ h₂ h4)
      · rw [bendPlane_of_le (not_le.1 h4).le]
        exact e.map_source hx
    refine h3.congr ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [bend, if_pos hy]
  · have h3 : x ∉ closedSquare e := fun h => hx h.1
    refine continuousAt_id.congr ?_
    filter_upwards [(isCompact_closedSquare he).isClosed.isOpen_compl.mem_nhds h3] with y hy
    exact (bend_of_notMem hy).symm

end FurtherNotions.LoopClass
