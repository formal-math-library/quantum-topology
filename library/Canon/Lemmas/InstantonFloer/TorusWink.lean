/-
Two parallel circles of the flat three-torus joined by a straight arc.
-/
import Canon.Lemmas.InstantonFloer.TorusCylinder
import Canon.Lemmas.InstantonFloer.TorusSlice
import Canon.Lemmas.Manifold.ChartCoordinateExchange

/-!
# Two parallel circles of the flat three-torus joined by an arc

In the flat torus `ℝ³ / ℤ³` with coordinates `(q₀, q₁, q₂)` take the two circles
`q₁ = 0, q₂ = 0` and `q₁ = 1/2, q₂ = 0` in the first coordinate direction, and the straight arc
`q₀ = 0, q₂ = 0, 0 ≤ q₁ ≤ 1/2` from one to the other.  The arc meets the circles exactly in its
two end points, at right angles, and the two-torus `q₁ = 1/4` between the circles misses them
and crosses the arc once.

## Main definitions

* `InstantonFloer.TorusWink.link`: the union of the two circles.
* `InstantonFloer.TorusWink.arc`: the arc.

## Main results

* `InstantonFloer.TorusWink.exists_chart_interior`, `exists_chart_end`: charts in which the arc is
  a coordinate line near its interior points, and near its end points the circles are a
  coordinate line and the arc is a half-line at right angles to it.
* `InstantonFloer.TorusWink.arc_inter_link`: the arc meets the circles in its two end points.
* `InstantonFloer.TorusWink.isSmoothSubmanifold_link`: the union of the two circles is a smooth
  submanifold of codimension two.
* `InstantonFloer.TorusWink.isTransverseSurface_link`, `isTransverseSurface_arc`: the two-torus
  `q₁ = 1/4` misses the circles and crosses the arc once.
* `InstantonFloer.TorusWink.not_exists_chart_cross`: two coordinate circles that cross are not a
  line and a half-line at right angles in any chart.
* `InstantonFloer.TorusWink.not_exists_chart_arc_end`: near an end point the arc is not a
  coordinate line of any chart.
-/

open Set Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusWink

open Manifold.FlatTorus InstantonFloer.TorusSlice

/-- Two parallel circles of the flat three-torus in the first coordinate direction: the points
with `q₁ = 0, q₂ = 0` and those with `q₁ = 1/2, q₂ = 0`. -/
def link : Set (FlatTorus 3) :=
  {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} ∪
    {q : FlatTorus 3 | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧ q 2 = 0}

/-- The straight arc `q₀ = 0, q₂ = 0, 0 ≤ q₁ ≤ 1/2` of the flat three-torus, from the circle
`q₁ = 0, q₂ = 0` to the circle `q₁ = 1/2, q₂ = 0`. -/
def arc : Set (FlatTorus 3) :=
  {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0 ∧
    ∃ s ∈ Icc (0 : ℝ) (1 / 2), q 1 = (s : AddCircle (1 : ℝ))}

/-- The point `(t, s, 0)` of `ℝ³`. -/
def pt (t s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![t, s, 0]

/-- The first coordinate of `(t, s, 0)`. -/
@[simp] theorem pt_apply_zero (t s : ℝ) : pt t s 0 = t := rfl

/-- The second coordinate of `(t, s, 0)`. -/
@[simp] theorem pt_apply_one (t s : ℝ) : pt t s 1 = s := rfl

/-- The third coordinate of `(t, s, 0)`. -/
@[simp] theorem pt_apply_two (t s : ℝ) : pt t s 2 = 0 := rfl

/-- The image of `w ∈ ℝ³` lies on the two circles exactly when `w₂` is an integer and `w₁` is an
integer or a half-integer. -/
theorem proj_mem_link_iff {w : EuclideanSpace ℝ (Fin 3)} :
    (proj w : FlatTorus 3) ∈ link ↔
      ((w 1 : AddCircle (1 : ℝ)) = 0 ∨ (w 1 : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
        ∧ (w 2 : AddCircle (1 : ℝ)) = 0 := by
  change ((w 1 : AddCircle (1 : ℝ)) = 0 ∧ (w 2 : AddCircle (1 : ℝ)) = 0) ∨
    ((w 1 : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      (w 2 : AddCircle (1 : ℝ)) = 0) ↔ _
  tauto

/-- Near the circle `q₁ = 0, q₂ = 0`: the image of a point `w` with `|w₁| < 1/2` and `|w₂| < 1`
lies on the two circles exactly when `w₁ = 0` and `w₂ = 0`. -/
theorem proj_mem_link_iff_zero {w : EuclideanSpace ℝ (Fin 3)} (h1 : |w 1| < 1 / 2)
    (h2 : |w 2| < 1) : (proj w : FlatTorus 3) ∈ link ↔ w 1 = 0 ∧ w 2 = 0 := by
  rw [proj_mem_link_iff, coe_eq_zero_iff h2, coe_eq_zero_iff (h1.trans (by norm_num))]
  have h3 : |w 1 - 1 / 2| < 1 := by
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith
  rw [coe_eq_coe_iff h3]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact ⟨h, h'⟩
    · rw [h] at h1
      norm_num at h1
  · rintro ⟨h, h'⟩
    exact ⟨Or.inl h, h'⟩

/-- Near the circle `q₁ = 1/2, q₂ = 0`: the image of a point `w` with `|w₁ - 1/2| < 1/2` and
`|w₂| < 1` lies on the two circles exactly when `w₁ = 1/2` and `w₂ = 0`. -/
theorem proj_mem_link_iff_half {w : EuclideanSpace ℝ (Fin 3)} (h1 : |w 1 - 1 / 2| < 1 / 2)
    (h2 : |w 2| < 1) : (proj w : FlatTorus 3) ∈ link ↔ w 1 = 1 / 2 ∧ w 2 = 0 := by
  have h4 : |w 1| < 1 := by
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith
  rw [proj_mem_link_iff, coe_eq_zero_iff h2, coe_eq_zero_iff h4,
    coe_eq_coe_iff (h1.trans (by norm_num))]
  constructor
  · rintro ⟨h | h, h'⟩
    · rw [h] at h1
      norm_num at h1
    · exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨Or.inr h, h'⟩

/-- Near the arc: the image of a point `w` with `|w₀| < 1`, `|w₂| < 1` and `w₁` within `1/4` of
some `s ∈ [0, 1/2]` lies on the arc exactly when `w₀ = 0`, `w₂ = 0` and `0 ≤ w₁ ≤ 1/2`. -/
theorem proj_mem_arc_iff {w : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2))
    (h0 : |w 0| < 1) (h1 : |w 1 - s| < 1 / 4) (h2 : |w 2| < 1) :
    (proj w : FlatTorus 3) ∈ arc ↔ w 0 = 0 ∧ w 2 = 0 ∧ 0 ≤ w 1 ∧ w 1 ≤ 1 / 2 := by
  change (w 0 : AddCircle (1 : ℝ)) = 0 ∧ (w 2 : AddCircle (1 : ℝ)) = 0 ∧
    (∃ r ∈ Icc (0 : ℝ) (1 / 2), (w 1 : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))) ↔ _
  rw [coe_eq_zero_iff h0, coe_eq_zero_iff h2]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r, hr, hwr⟩
    have h3 : |w 1 - r| < 1 := by
      obtain ⟨hs0, hs1⟩ := hs
      obtain ⟨hr0, hr1⟩ := hr
      rw [abs_lt] at h1 ⊢
      constructor <;> linarith
    rw [(coe_eq_coe_iff h3).1 hwr]
    exact hr
  · intro h
    exact ⟨w 1, h, rfl⟩

/-- The image of the point `(0, s, 0)` with `0 ≤ s ≤ 1/2` lies on the arc. -/
theorem proj_pt_mem_arc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    (proj (pt 0 s) : FlatTorus 3) ∈ arc :=
  ⟨rfl, rfl, s, hs, rfl⟩

/-- The points of the arc are the images of the points `(0, s, 0)` with `0 ≤ s ≤ 1/2`. -/
theorem mem_arc_iff {x : FlatTorus 3} :
    x ∈ arc ↔ ∃ s ∈ Icc (0 : ℝ) (1 / 2), x = proj (pt 0 s) := by
  constructor
  · rintro ⟨h0, h2, s, hs, h1⟩
    refine ⟨s, hs, ?_⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro ⟨s, hs, rfl⟩
    exact proj_pt_mem_arc hs

/-- The arc is a closed subset of the torus. -/
theorem isClosed_arc : IsClosed arc := by
  have h : arc = (fun s : ℝ => (proj (pt 0 s) : FlatTorus 3)) '' Icc (0 : ℝ) (1 / 2) := by
    ext x
    rw [mem_arc_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
  rw [h]
  refine (isCompact_Icc.image ?_).isClosed
  refine continuous_proj.comp ?_
  have h1 : Continuous fun s : ℝ => (![0, s, 0] : Fin 3 → ℝ) :=
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 _).comp h1

/-- The image of `(0, s, 0)` with `0 ≤ s ≤ 1/2` lies on the two circles only for `s = 0` and
`s = 1/2`. -/
theorem proj_pt_mem_link_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    (proj (pt 0 s) : FlatTorus 3) ∈ link ↔ s = 0 ∨ s = 1 / 2 := by
  obtain ⟨hs0, hs1⟩ := hs
  have h1 : |s| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h2 : |s - 1 / 2| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [proj_mem_link_iff]
  simp only [pt_apply_one, pt_apply_two]
  rw [coe_eq_zero_iff h1, coe_eq_coe_iff h2]
  simp

/-- The arc meets the two circles exactly in its two end points, the images of `(0, 0, 0)` and
of `(0, 1/2, 0)`. -/
theorem arc_inter_link :
    arc ∩ link = {(proj (pt 0 0) : FlatTorus 3), proj (pt 0 (1 / 2))} := by
  ext x
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hxl⟩
    obtain ⟨s, hs, rfl⟩ := mem_arc_iff.1 hx
    rcases (proj_pt_mem_link_iff hs).1 hxl with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · have hs : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
      exact ⟨proj_pt_mem_arc hs, (proj_pt_mem_link_iff hs).2 (Or.inl rfl)⟩
    · have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
      exact ⟨proj_pt_mem_arc hs, (proj_pt_mem_link_iff hs).2 (Or.inr rfl)⟩

/-- Around the image of `(t, s, 0)` there is a chart of the smooth structure of the torus whose
domain consists of images of points `w` within `ε` of `(t, s, 0)` in every coordinate, and whose
value at the image of such a `w` is `R (w - (t, s, 0))`, for any linear equivalence `R`. -/
theorem exists_chart_at (t s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (R : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (FlatTorus 3), (proj (pt t s) : FlatTorus 3) ∈ φ.source ∧
      ∀ y ∈ φ.source, ∃ w : EuclideanSpace ℝ (Fin 3), proj w = y ∧ |w 0 - t| < ε ∧
        |w 1 - s| < ε ∧ |w 2| < ε ∧ φ y = R (w - pt t s) := by
  obtain ⟨φ₀, hφ₀, hx, h⟩ := exists_translationChart (pt t s) hε
  obtain ⟨φ, hφ, hsrc, hφR⟩ := Manifold.exists_chart_comp_continuousLinearEquiv hφ₀ R
  refine ⟨φ, hφ, hsrc ▸ hx, fun y hy => ?_⟩
  obtain ⟨w, hw, hwε, hφw⟩ := h y (hsrc ▸ hy)
  refine ⟨w, hw, by simpa using hwε 0, by simpa using hwε 1, by simpa using hwε 2, ?_⟩
  rw [hφR, hφw]

/-- **Charts along the arc.**  Every point of the arc off the two circles lies in the domain of
a chart of the smooth structure in which the arc is the line where the second and the third
coordinate vanish. -/
theorem exists_chart_interior :
    ∀ x ∈ arc \ link, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (FlatTorus 3), x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ arc ↔ φ y 1 = 0 ∧ φ y 2 = 0 := by
  rintro x ⟨hx, hxl⟩
  obtain ⟨s, hs, rfl⟩ := mem_arc_iff.1 hx
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 fun h => hxl ((proj_pt_mem_link_iff hs).2 (Or.inl h.symm))
  have hs1 : s < 1 / 2 := by
    refine lt_of_le_of_ne hs.2 fun h => hxl ((proj_pt_mem_link_iff hs).2 (Or.inr h))
  have hε : 0 < min s (1 / 2 - s) := lt_min hs0 (by linarith)
  obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at 0 s hε Manifold.exchangeZeroOne
  refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
  obtain ⟨w, rfl, hw0, hw1, hw2, hφw⟩ := h y hy
  have hle1 : min s (1 / 2 - s) ≤ s := min_le_left _ _
  have hle2 : min s (1 / 2 - s) ≤ 1 / 2 - s := min_le_right _ _
  rw [sub_zero] at hw0
  rw [abs_lt] at hw0 hw1 hw2
  rw [proj_mem_arc_iff hs (abs_lt.2 ⟨by linarith, by linarith⟩)
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩), hφw]
  simp only [Manifold.exchangeZeroOne_apply_one, Manifold.exchangeZeroOne_apply_two,
    PiLp.sub_apply, pt_apply_zero, pt_apply_two, sub_zero]
  constructor
  · rintro ⟨h0, h2, -, -⟩
    exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩
    exact ⟨h0, h2, by linarith, by linarith⟩

/-- **Charts at the ends of the arc.**  Each of the two points where the arc meets the circles
lies in the domain of a chart of the smooth structure in which the circles are the line where
the second and the third coordinate vanish, and the arc is the half-line where the first and
the third coordinate vanish and the second is nonnegative. -/
theorem exists_chart_end :
    ∀ k ∈ arc ∩ link, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (FlatTorus 3), k ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ link ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
        (y ∈ arc ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1) := by
  intro k hk
  rw [arc_inter_link] at hk
  rcases hk with rfl | rfl
  · obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at 0 0 (by norm_num : (0 : ℝ) < 1 / 4)
      (ContinuousLinearEquiv.refl ℝ _)
    refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
    obtain ⟨w, rfl, hw0, hw1, hw2, hφw⟩ := h y hy
    rw [sub_zero] at hw0 hw1
    have hw1' := abs_lt.1 hw1
    rw [proj_mem_link_iff_zero (hw1.trans (by norm_num)) (hw2.trans (by norm_num)),
      proj_mem_arc_iff (s := 0) ⟨le_rfl, by norm_num⟩ (hw0.trans (by norm_num))
        (by simpa using hw1) (hw2.trans (by norm_num)), hφw]
    simp only [ContinuousLinearEquiv.refl_apply, PiLp.sub_apply, pt_apply_zero, pt_apply_one,
      pt_apply_two, sub_zero]
    refine ⟨trivial, ?_⟩
    constructor
    · rintro ⟨h0, h2, h1, -⟩
      exact ⟨h0, h2, h1⟩
    · rintro ⟨h0, h2, h1⟩
      exact ⟨h0, h2, h1, by linarith [hw1'.2]⟩
  · obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at 0 (1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
      Manifold.flipOne
    refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
    obtain ⟨w, rfl, hw0, hw1, hw2, hφw⟩ := h y hy
    rw [sub_zero] at hw0
    have hw1' := abs_lt.1 hw1
    rw [proj_mem_link_iff_half (hw1.trans (by norm_num)) (hw2.trans (by norm_num)),
      proj_mem_arc_iff (s := 1 / 2) ⟨by norm_num, le_rfl⟩ (hw0.trans (by norm_num))
        hw1 (hw2.trans (by norm_num)), hφw]
    simp only [Manifold.flipOne_apply_zero, Manifold.flipOne_apply_one,
      Manifold.flipOne_apply_two, PiLp.sub_apply, pt_apply_zero, pt_apply_one, pt_apply_two,
      sub_zero]
    constructor
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, h2⟩
    · constructor
      · rintro ⟨h0, h2, -, h1⟩
        exact ⟨h0, h2, by linarith⟩
      · rintro ⟨h0, h2, h1⟩
        exact ⟨h0, h2, by linarith [hw1'.1], by linarith⟩

/-- The union of the two circles is a smooth submanifold of codimension two of the torus. -/
theorem isSmoothSubmanifold_link : IsSmoothSubmanifold (𝓡 3) link := by
  have hcl : ∀ c : AddCircle (1 : ℝ), IsClosed {q : FlatTorus 3 | q 1 = c ∧ q 2 = 0} := fun c =>
    (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1)
      continuous_const).inter
      (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 2)
        continuous_const)
  refine ⟨(hcl 0).union (hcl _), fun x hx => ?_⟩
  have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
  rcases hx with hx | hx
  · have hxp : x = proj (pt (lift x 0) 0) := by
      funext i
      fin_cases i
      · exact (congrFun (proj_lift x) 0).symm
      · exact hx.1
      · exact hx.2
    obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at (lift x 0) 0 hquarter
      (ContinuousLinearEquiv.refl ℝ _)
    refine ⟨φ, hφ, hxp ▸ hxφ, fun y hy => ?_⟩
    obtain ⟨w, rfl, -, hw1, hw2, hφw⟩ := h y hy
    rw [sub_zero] at hw1
    rw [proj_mem_link_iff_zero (hw1.trans (by norm_num)) (hw2.trans (by norm_num)), hφw]
    simp [Fin.forall_fin_succ]
  · have hxp : x = proj (pt (lift x 0) (1 / 2)) := by
      funext i
      fin_cases i
      · exact (congrFun (proj_lift x) 0).symm
      · exact hx.1
      · exact hx.2
    obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at (lift x 0) (1 / 2) hquarter
      (ContinuousLinearEquiv.refl ℝ _)
    refine ⟨φ, hφ, hxp ▸ hxφ, fun y hy => ?_⟩
    obtain ⟨w, rfl, -, hw1, hw2, hφw⟩ := h y hy
    rw [proj_mem_link_iff_half (hw1.trans (by norm_num)) (hw2.trans (by norm_num)), hφw]
    simp [Fin.forall_fin_succ, sub_eq_zero]

/-- The two-torus `q₁ = 1/4` of the flat three-torus is a closed bicollared surface that misses
the two circles. -/
theorem isTransverseSurface_link :
    IsTransverseSurface link
      {q : FlatTorus 3 | q 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))} ∅ := by
  refine TorusSlice.isTransverseSurface 1 (1 / 4) (r := 1 / 8) (by norm_num) (by norm_num) _ _
    fun y s hs hys => ?_
  simp only [Finset.notMem_empty, false_and, exists_false, iff_false]
  rw [abs_lt] at hs
  have h1 : |s| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have h2 : |s - 1 / 2| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  rintro (⟨h, -⟩ | ⟨h, -⟩)
  · have h3 : s = 0 := (coe_eq_zero_iff h1).1 (hys.symm.trans h)
    linarith [hs.1]
  · have h3 : s = 1 / 2 := (coe_eq_coe_iff h2).1 (hys.symm.trans h)
    linarith [hs.2]

/-- The two-torus `q₁ = 1/4` of the flat three-torus crosses the arc in one point,
transversely. -/
theorem isTransverseSurface_arc :
    ∃ G : Finset {q : FlatTorus 3 | q 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))},
      IsTransverseSurface arc {q : FlatTorus 3 | q 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))} G ∧
        G.card = 1 := by
  refine ⟨{⟨proj (pt 0 (1 / 4)), rfl⟩}, ?_, Finset.card_singleton _⟩
  refine TorusSlice.isTransverseSurface 1 (1 / 4) (r := 1 / 8) (by norm_num) (by norm_num) _ _
    fun y s hs hys => ?_
  simp only [Finset.mem_singleton, exists_eq_left, Fin.forall_fin_two]
  change y 0 = 0 ∧ y 2 = 0 ∧ (∃ r ∈ Icc (0 : ℝ) (1 / 2), y 1 = (r : AddCircle (1 : ℝ))) ↔
    (0 : AddCircle (1 : ℝ)) = y 0 ∧ (0 : AddCircle (1 : ℝ)) = y 2
  rw [abs_lt] at hs
  constructor
  · rintro ⟨h0, h2, -⟩
    exact ⟨h0.symm, h2.symm⟩
  · rintro ⟨h0, h2⟩
    exact ⟨h0.symm, h2.symm, s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hys⟩

/-- The point `(0, s, 0)` depends continuously on `s`. -/
theorem continuous_pt : Continuous fun s : ℝ => pt 0 s := by
  have h1 : Continuous fun s : ℝ => (![0, s, 0] : Fin 3 → ℝ) :=
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 _).comp h1

/-- **Two circles that cross are not a curve ending on a link.**  The coordinate circle
`q₀ = 0, q₂ = 0` runs through the origin of the torus and on to the other side of the circle
`q₁ = 0, q₂ = 0`.  Hence no chart at the origin carries the second circle to the line where the
second and the third coordinate vanish and the first circle to the half-line where the first
and the third coordinate vanish and the second is nonnegative. -/
theorem not_exists_chart_cross :
    ¬ ∃ φ : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3)),
      (0 : FlatTorus 3) ∈ φ.source ∧ ∀ y ∈ φ.source,
        (y ∈ {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
          (y ∈ {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0} ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1) := by
  rintro ⟨φ, h0, h⟩
  set γ : ℝ → FlatTorus 3 := fun t => proj (pt 0 t) with hγ
  have hγ0 : γ 0 = 0 := by
    funext i
    fin_cases i <;> rfl
  have hγc : Continuous γ := continuous_proj.comp continuous_pt
  have hγC : ∀ t, γ t ∈ {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0} := fun t => ⟨rfl, rfl⟩
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ t, |t| < δ → γ t ∈ φ.source := by
    have hop : IsOpen (γ ⁻¹' φ.source) := φ.open_source.preimage hγc
    have h0' : (0 : ℝ) ∈ γ ⁻¹' φ.source := by
      rw [mem_preimage, hγ0]
      exact h0
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hop 0 h0'
    exact ⟨δ, hδ, fun t ht => hb (by simpa [Real.dist_eq] using ht)⟩
  set η := min δ (1 / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hsrc : ∀ t, |t| < η → γ t ∈ φ.source := fun t ht => hδs t (ht.trans_le hηδ)
  set f : ℝ → ℝ := fun t => φ (γ t) 1 with hf
  have hfc : ContinuousOn f (Icc (-(η / 2)) (η / 2)) := by
    have h1 : ContinuousOn (fun t => φ (γ t)) (Icc (-(η / 2)) (η / 2)) :=
      φ.continuousOn.comp hγc.continuousOn fun t ht =>
        hsrc t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact (EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn h1
  have hcoord : ∀ t, |t| < η → φ (γ t) 0 = 0 ∧ φ (γ t) 2 = 0 ∧ 0 ≤ f t := fun t ht =>
    (h _ (hsrc t ht)).2.1 (hγC t)
  have hzero : |(0 : ℝ)| < η := by simpa using hη0
  have hf0 : f 0 = 0 := by
    have h1 : γ 0 ∈ {q : FlatTorus 3 | q 1 = 0 ∧ q 2 = 0} := by
      rw [hγ0]
      exact ⟨rfl, rfl⟩
    exact ((h _ (hsrc 0 hzero)).1.1 h1).1
  have hinj : ∀ s t, |s| < η → |t| < η → f s = f t → s = t := by
    intro s t hs ht hst
    have h1 : φ (γ s) = φ (γ t) := by
      ext i
      fin_cases i
      · exact (hcoord s hs).1.trans (hcoord t ht).1.symm
      · exact hst
      · exact (hcoord s hs).2.1.trans (hcoord t ht).2.1.symm
    have h2 : γ s = γ t := φ.injOn (hsrc s hs) (hsrc t ht) h1
    have h3 : ((s : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := congrFun h2 1
    refine (coe_eq_coe_iff ?_).1 h3
    rw [abs_lt] at hs ht ⊢
    constructor <;> linarith
  have hpos : ∀ t, |t| < η → t ≠ 0 → 0 < f t := fun t ht ht0 =>
    lt_of_le_of_ne (hcoord t ht).2.2 fun h' => ht0 (hinj t 0 ht hzero (h'.symm.trans hf0.symm))
  have hhalf : |η / 2| < η := by
    rw [abs_of_pos (by linarith)]
    linarith
  have ha : 0 < f (-(η / 2)) := hpos _ (by rwa [abs_neg]) (by linarith)
  have hb : 0 < f (η / 2) := hpos _ hhalf (by linarith)
  obtain ⟨m, hm0, hma, hmb⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ f (-(η / 2)) ∧ m ≤ f (η / 2) :=
    ⟨min (f (-(η / 2))) (f (η / 2)), lt_min ha hb, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨t₁, ht₁, hft₁⟩ : ∃ t ∈ Icc (-(η / 2)) 0, f t = m :=
    intermediate_value_Icc' (by linarith) (hfc.mono (Icc_subset_Icc le_rfl (by linarith)))
      ⟨by rw [hf0]; exact hm0.le, hma⟩
  obtain ⟨t₂, ht₂, hft₂⟩ : ∃ t ∈ Icc 0 (η / 2), f t = m :=
    intermediate_value_Icc (by linarith) (hfc.mono (Icc_subset_Icc (by linarith) le_rfl))
      ⟨by rw [hf0]; exact hm0.le, hmb⟩
  have h12 : t₁ = t₂ := hinj t₁ t₂
    (by rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2])
    (by rw [abs_lt]; constructor <;> linarith [ht₂.1, ht₂.2]) (hft₁.trans hft₂.symm)
  have ht0 : t₁ = 0 := le_antisymm ht₁.2 (h12 ▸ ht₂.1)
  rw [ht0, hf0] at hft₁
  exact hm0.ne hft₁

/-- Every point of the coordinate circle `q₀ = 0, q₂ = 0` lies in the domain of a chart of the
smooth structure of the torus in which this circle is the line where the second and the third
coordinate vanish. -/
theorem exists_chart_crossCircle :
    ∀ x ∈ {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0},
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (FlatTorus 3), x ∈ φ.source ∧
        ∀ y ∈ φ.source, y ∈ {q : FlatTorus 3 | q 0 = 0 ∧ q 2 = 0} ↔ φ y 1 = 0 ∧ φ y 2 = 0 := by
  rintro x ⟨hx0, hx2⟩
  obtain ⟨φ₀, hφ₀, hxφ₀, hc⟩ := exists_centredChart x
  obtain ⟨φ, hφ, hsrc, hφR⟩ :=
    Manifold.exists_chart_comp_continuousLinearEquiv hφ₀ Manifold.exchangeZeroOne
  refine ⟨φ, hφ, hsrc ▸ hxφ₀, fun y hy => ?_⟩
  have h0 := hc y (hsrc ▸ hy) 0
  have h2 := hc y (hsrc ▸ hy) 2
  rw [hx0] at h0
  rw [hx2] at h2
  rw [hφR]
  simp only [Manifold.exchangeZeroOne_apply_one, Manifold.exchangeZeroOne_apply_two]
  exact and_congr h0 h2

/-- **The ends of the arc are not interior points of a curve.**  No chart at the end point
`(0, 0, 0)` of the arc carries the arc to the line where the second and the third coordinate
vanish: the arc stops at this point, and a line goes on through it. -/
theorem not_exists_chart_arc_end :
    ¬ ∃ φ : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3)),
      (proj (pt 0 0) : FlatTorus 3) ∈ φ.source ∧
        ∀ y ∈ φ.source, y ∈ arc ↔ φ y 1 = 0 ∧ φ y 2 = 0 := by
  rintro ⟨φ, h0, h⟩
  have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  obtain ⟨hp1, hp2⟩ := (h _ h0).1 (proj_pt_mem_arc hs0)
  obtain ⟨ψ, -, hxψ, hψ⟩ := exists_chart_at 0 0 (by norm_num : (0 : ℝ) < 1 / 4)
    (ContinuousLinearEquiv.refl ℝ _)
  set p := φ (proj (pt 0 0)) with hp
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u => p + u • EuclideanSpace.single 0 (1 : ℝ) with hℓ
  have hℓc : Continuous ℓ := by fun_prop
  have hℓ0 : ℓ 0 = p := by simp [hℓ]
  have hpt : p ∈ φ.target := φ.map_source h0
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ℓ u ∈ φ.target ∧ φ.symm (ℓ u) ∈ ψ.source := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), ℓ u ∈ φ.target :=
      hℓc.continuousAt.preimage_mem_nhds (by rw [hℓ0]; exact φ.open_target.mem_nhds hpt)
    have h2 : ContinuousAt (fun u => φ.symm (ℓ u)) 0 :=
      ContinuousAt.comp (f := ℓ) (g := φ.symm) (by rw [hℓ0]; exact φ.symm.continuousAt hpt)
        hℓc.continuousAt
    have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), φ.symm (ℓ u) ∈ ψ.source := by
      refine h2.preimage_mem_nhds ?_
      simp only [hℓ0]
      rw [hp, φ.left_inv h0]
      exact ψ.open_source.mem_nhds hxψ
    exact h1.and h3
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η := ε / 2 with hη
  have hη0 : 0 < η := half_pos hε
  have hin : ∀ u ∈ Icc (-η) η, ℓ u ∈ φ.target ∧ φ.symm (ℓ u) ∈ ψ.source := fun u hu =>
    hball (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hkey : ∀ u ∈ Icc (-η) η, ψ (φ.symm (ℓ u)) 0 = 0 ∧ ψ (φ.symm (ℓ u)) 2 = 0 ∧
      0 ≤ ψ (φ.symm (ℓ u)) 1 := by
    intro u hu
    obtain ⟨ht, hs⟩ := hin u hu
    have harc : φ.symm (ℓ u) ∈ arc := by
      refine (h _ (φ.map_target ht)).2 ?_
      rw [φ.right_inv ht]
      simp [hℓ, hp1, hp2]
    obtain ⟨w, hw, hw0, hw1, hw2, hψw⟩ := hψ _ hs
    rw [← hw] at harc
    rw [sub_zero] at hw0 hw1
    have h4 := (proj_mem_arc_iff hs0 (hw0.trans (by norm_num)) (by simpa using hw1)
      (hw2.trans (by norm_num))).1 harc
    rw [hψw]
    simp only [ContinuousLinearEquiv.refl_apply, PiLp.sub_apply, pt_apply_zero, pt_apply_one,
      pt_apply_two, sub_zero]
    exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
  set F : ℝ → ℝ := fun u => ψ (φ.symm (ℓ u)) 1 with hF
  have hFc : ContinuousOn F (Icc (-η) η) := by
    have h1 : ContinuousOn (fun u => φ.symm (ℓ u)) (Icc (-η) η) :=
      φ.continuousOn_symm.comp hℓc.continuousOn fun u hu => (hin u hu).1
    have h2 : ContinuousOn (fun u => ψ (φ.symm (ℓ u))) (Icc (-η) η) :=
      ψ.continuousOn.comp h1 fun u hu => (hin u hu).2
    exact (EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn h2
  have hFinj : InjOn F (Icc (-η) η) := by
    intro u hu u' hu' huu'
    have h1 : ψ (φ.symm (ℓ u)) = ψ (φ.symm (ℓ u')) := by
      ext i
      fin_cases i
      · exact (hkey u hu).1.trans (hkey u' hu').1.symm
      · exact huu'
      · exact (hkey u hu).2.1.trans (hkey u' hu').2.1.symm
    have h2 : φ.symm (ℓ u) = φ.symm (ℓ u') := ψ.injOn (hin u hu).2 (hin u' hu').2 h1
    have h3 : ℓ u = ℓ u' := φ.symm.injOn (hin u hu).1 (hin u' hu').1 h2
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h3
    simpa [hℓ] using h4
  have hF0 : F 0 = 0 := by
    obtain ⟨w, hw, -, hw1, -, hψw⟩ := hψ _ hxψ
    have h1 : F 0 = ψ (proj (pt 0 0)) 1 := by
      simp only [hF, hℓ0]
      rw [hp, φ.left_inv h0]
    have h5 : ((w 1 : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun hw 1
    rw [sub_zero] at hw1
    have h6 := (coe_eq_zero_iff (hw1.trans (by norm_num))).1 h5
    rw [h1, hψw]
    simp [h6]
  have hmem0 : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη0.le⟩
  have hmemL : -η ∈ Icc (-η) η := ⟨le_rfl, by linarith⟩
  have hmemR : η ∈ Icc (-η) η := ⟨by linarith, le_rfl⟩
  rcases hFc.strictMonoOn_of_injOn_Icc' (by linarith) hFinj with hmono | hanti
  · have h1 := hmono hmemL hmem0 (by linarith)
    have h2 : 0 ≤ F (-η) := (hkey (-η) hmemL).2.2
    linarith
  · have h1 := hanti hmem0 hmemR hη0
    have h2 : 0 ≤ F η := (hkey η hmemR).2.2
    linarith

end InstantonFloer.TorusWink
