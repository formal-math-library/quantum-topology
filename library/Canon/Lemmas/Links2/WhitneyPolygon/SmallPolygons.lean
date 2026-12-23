/-
Whitney polygons with two and three sides are the Whitney disks and the Whitney triangles.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Polygons with two and three sides

## Main definitions

* `Published2.WhitneyPolygon.diskVertices`, `triangleVertices`: the vertices of the library's
  Whitney disks and of its Whitney triangles.

## Main results

* `Published2.WhitneyPolygon.isWhitneyPolygon_iff`: polygons in terms of the points `exp (i t)`.
* `Published2.WhitneyPolygon.isWhitneyPolygon_disk_iff`, `isWhitneyPolygon_triangle_iff`: polygons
  with these vertices are Whitney disks and Whitney triangles.
-/

noncomputable section

open Complex Metric Set

open HeegaardFloer HeegaardFloer.ModelDisk

open scoped Real

namespace Published2.WhitneyPolygon

section Polygons

variable {X : Type*} [TopologicalSpace X] {m : ℕ} {P : PolygonVertices m} {T : Fin (m + 1) → Set X}
  {x : Fin m → X} {y : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The other form, in terms of the points `exp (i t)` of the disk. -/
theorem isWhitneyPolygon_iff :
    IsWhitneyPolygon P T x y u ↔ u (circlePt (P.angle 0)) = y ∧
      (∀ i : Fin m, u (circlePt (P.angle i.succ.castSucc)) = x i) ∧
      ∀ j : Fin (m + 1), ∀ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc),
        u (circlePt t) ∈ T j := by
  have e {t : ℝ} {z : closedBall (0 : ℂ) 1} (h : (z : ℂ) = Complex.exp (t * I)) :
      z = circlePt t := Subtype.ext h
  exact ⟨fun h => ⟨h.1 _ rfl, fun i => h.2.1 i _ rfl, fun j t ht => h.2.2 j t ht _ rfl⟩,
    fun h => ⟨fun z hz => e hz ▸ h.1, fun i z hz => e hz ▸ h.2.1 i,
      fun j t ht z hz => e hz ▸ h.2.2 j t ht⟩⟩

end Polygons

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The vertices `i` and `-i` of the polygon with two sides. -/
def diskVertices : PolygonVertices 1 where
  angle := ![π / 2, -(π / 2), -(3 * π / 2)]
  strictAnti_angle := by
    have hπ := Real.pi_pos
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i
    · change -(π / 2) < π / 2
      linarith
    · change -(3 * π / 2) < -(π / 2)
      linarith
  angle_last := by
    change -(3 * π / 2) = π / 2 - 2 * π
    ring

/-- The vertices `i`, `-i` and `-1` of the polygon with three sides. -/
def triangleVertices : PolygonVertices 2 where
  angle := ![π / 2, -(π / 2), -π, -(3 * π / 2)]
  strictAnti_angle := by
    have hπ := Real.pi_pos
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i
    · change -(π / 2) < π / 2
      linarith
    · change -π < -(π / 2)
      linarith
    · change -(3 * π / 2) < -π
      linarith
  angle_last := by
    change -(3 * π / 2) = π / 2 - 2 * π
    ring

/-- The points of the disk with the angles `t - 2π` and `t` agree. -/
theorem circlePt_sub_two_pi (t : ℝ) : circlePt (t - 2 * π) = circlePt t :=
  Subtype.ext (by
    change Complex.exp _ = Complex.exp _
    rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.exp_sub_two_pi])

/-- The polygons with two sides are the Whitney disks of the library: `T_0` carries the right
half of the circle and `T_1` the left half, `x_1` is the image of `-i` and `y` that of `i`. -/
theorem isWhitneyPolygon_disk_iff :
    IsWhitneyPolygon diskVertices ![Tα, Tβ] ![x] y u ↔ IsWhitneyDisk Tα Tβ x y u := by
  rw [isWhitneyPolygon_iff]
  constructor
  · rintro ⟨hy, hx, hT⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
    · rw [show z = circlePt (-(π / 2)) from Subtype.ext (hz.trans coe_circlePt_neg_pi_div_two.symm)]
      exact hx 0
    · rw [show z = circlePt (π / 2) from Subtype.ext (hz.trans coe_circlePt_pi_div_two.symm)]
      exact hy
    · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonneg hz hr
      exact hT 0 t ht
    · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hr
      rw [← circlePt_sub_two_pi]
      exact hT 1 (t - 2 * π) ⟨show -(3 * π / 2) ≤ t - 2 * π by linarith [ht.1],
        show t - 2 * π ≤ -(π / 2) by linarith [ht.2]⟩
  · rintro ⟨hx, hy, hα, hβ⟩
    refine ⟨hy _ coe_circlePt_pi_div_two, fun i => ?_, fun j t ht => ?_⟩
    · fin_cases i
      exact hx _ coe_circlePt_neg_pi_div_two
    · fin_cases j
      · refine hα _ (norm_circlePt t) ?_
        rw [re_circlePt]
        exact Real.cos_nonneg_of_mem_Icc ht
      · have h1 : -(3 * π / 2) ≤ t := ht.1
        have h2 : t ≤ -(π / 2) := ht.2
        refine hβ _ (norm_circlePt t) ?_
        rw [re_circlePt, ← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-- The polygons with three sides are the Whitney triangles of the library. -/
theorem isWhitneyPolygon_triangle_iff :
    IsWhitneyPolygon triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u ↔
      FloerAnalysis.IsWhitneyTriangle Tα Tβ Tγ x y v u := by
  have hπ := Real.pi_pos
  have e1 : (circlePt (-π) : ℂ) = -1 := by
    rw [coe_circlePt, ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [isWhitneyPolygon_iff]
  constructor
  · rintro ⟨hv, hx, hT⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr hi => ?_,
      fun z hz hr hi => ?_⟩
    · rw [show z = circlePt (-(π / 2)) from Subtype.ext (hz.trans coe_circlePt_neg_pi_div_two.symm)]
      exact hx 0
    · rw [show z = circlePt (-π) from Subtype.ext (hz.trans e1.symm)]
      exact hx 1
    · rw [show z = circlePt (π / 2) from Subtype.ext (hz.trans coe_circlePt_pi_div_two.symm)]
      exact hv
    · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonneg hz hr
      exact hT 0 t ht
    · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hr
      have h1 : π ≤ t := by
        by_contra h
        rw [im_circlePt] at hi
        exact absurd (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (not_le.1 h)) hi.not_gt
      rw [← circlePt_sub_two_pi]
      exact hT 1 _ ⟨show -π ≤ t - 2 * π by linarith, show t - 2 * π ≤ -(π / 2) by linarith [ht.2]⟩
    · obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hr
      have h1 : t ≤ π := by
        by_contra h
        rw [im_circlePt, ← neg_neg (Real.sin t), ← Real.sin_sub_pi, Left.nonneg_neg_iff] at hi
        exact absurd (Real.sin_pos_of_pos_of_lt_pi (by linarith [not_le.1 h])
          (by linarith [ht.2])) hi.not_gt
      rw [← circlePt_sub_two_pi]
      exact hT 2 _ ⟨show -(3 * π / 2) ≤ t - 2 * π by linarith [ht.1],
        show t - 2 * π ≤ -π by linarith⟩
  · rintro ⟨hx, hy, hv, hα, hβ, hγ⟩
    refine ⟨hv _ coe_circlePt_pi_div_two, fun i => ?_, fun j t ht => ?_⟩
    · fin_cases i
      · exact hx _ coe_circlePt_neg_pi_div_two
      · exact hy _ e1
    · fin_cases j
      · refine hα _ (norm_circlePt t) ?_
        rw [re_circlePt]
        exact Real.cos_nonneg_of_mem_Icc ht
      · have h1 : -π ≤ t := ht.1
        have h2 : t ≤ -(π / 2) := ht.2
        refine hβ _ (norm_circlePt t) ?_ ?_
        · rw [re_circlePt, ← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        · rw [im_circlePt]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h1
      · have h1 : -(3 * π / 2) ≤ t := ht.1
        have h2 : t ≤ -π := ht.2
        refine hγ _ (norm_circlePt t) ?_ ?_
        · rw [re_circlePt, ← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        · rw [im_circlePt, ← Real.sin_add_two_pi]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

end Published2.WhitneyPolygon
