/-
Two concentric circles on the triangulated once-punctured torus.
-/
import Canon.Lemmas.Links2.NormalCurve.TorusCurves
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# Two concentric circles on the triangulated once-punctured torus

Two concentric circles about a point of the longitude, for use in examples.  The right half of each
circle turns back in the second triangle and cuts a half disc off it.  Two further circles lie
inside the half disc of the larger one.

## Main definitions

* `Published2.NormalCurve.Concentric.circles`: the two circles.
* `Published2.NormalCurve.Concentric.passage`: their passages through the second triangle.
* `Published2.NormalCurve.Concentric.dots`: the circles inside the half disc.

## Main result

* `Published2.NormalCurve.Concentric.mem_connectedComponentIn_iff`: the half disc.
-/

namespace Published2.NormalCurve.Concentric

open Real Set Surface

/-- The radii of the two circles. -/
noncomputable def radius (i : Bool) : ℝ :=
  if i then 1 / 8 else 1 / 16

/-- The radii are positive and at most `1 / 8`. -/
theorem radius_bounds (i : Bool) : 0 < radius i ∧ radius i ≤ 1 / 8 := by
  cases i <;> norm_num [radius]

/-- The two concentric circles about the point of the longitude at height `1 / 2`. -/
noncomputable def circles (i : Bool) : ℝ → puncturedTorus :=
  angleCurve (fun t => radius i * cos (2 * π * t)) (fun t => 1 / 2 + radius i * sin (2 * π * t))
    fun t => exp_ne_one ⟨1 / 2 + radius i * sin (2 * π * t), by
      obtain ⟨h1, h2⟩ := radius_bounds i
      have h3 := neg_one_le_sin (2 * π * t)
      have h4 := sin_le_one (2 * π * t)
      constructor <;> nlinarith⟩

/-- The point of the second triangle over the time `t` of the right half of a circle. -/
noncomputable def passage (i : Bool) (t : ℝ) : idealTriangle :=
  ⟨![1 / 2 - radius i * sin (2 * π * t), radius i * |cos (2 * π * t)|,
      1 / 2 + radius i * sin (2 * π * t) - radius i * |cos (2 * π * t)|], by
    obtain ⟨h1, h2⟩ := radius_bounds i
    have h3 := neg_one_le_sin (2 * π * t)
    have h4 := sin_le_one (2 * π * t)
    have h5 : |cos (2 * π * t)| ≤ 1 := abs_cos_le_one _
    have h6 := abs_nonneg (cos (2 * π * t))
    refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_three]; ring⟩, fun i => ne_of_lt ?_⟩ <;>
      fin_cases i <;> simp <;> nlinarith⟩

/-- The right half of each circle is a returning arc in the second triangle. -/
theorem passage_spec (i : Bool) :
    ContinuousOn (passage i) (Icc (-1 / 4) (1 / 4)) ∧
      (∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
        IdealTriangulation.puncturedTorus.faceMap 1 (passage i t) = circles i t) ∧
      (∀ t ∈ Ioo (-1 / 4 : ℝ) (1 / 4), ∀ j, 0 < (passage i t : Fin 3 → ℝ) j) ∧
      (passage i (-1 / 4) : Fin 3 → ℝ) = ![1 / 2 + radius i, 0, 1 / 2 - radius i] ∧
      (passage i (1 / 4) : Fin 3 → ℝ) = ![1 / 2 - radius i, 0, 1 / 2 + radius i] := by
  obtain ⟨r1, r2⟩ := radius_bounds i
  refine ⟨?_, fun t ht => ?_, fun t ht j => ?_, ?_, ?_⟩
  · refine (Continuous.subtype_mk (continuous_pi fun j => ?_) _).continuousOn
    fin_cases j <;> simp <;> fun_prop
  · have h1 : 0 ≤ cos (2 * π * t) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [ht.1, pi_pos]) (by nlinarith [ht.2, pi_pos])
    refine Subtype.ext ?_
    rw [IdealTriangulation.puncturedTorus_faceMap_coe, IdealTriangulation.torusMap_one]
    refine Prod.ext ?_ ?_
    · change Circle.exp (2 * π * (radius i * |cos (2 * π * t)|)) =
        Circle.exp (2 * π * (radius i * cos (2 * π * t)))
      rw [abs_of_nonneg h1]
    · change Circle.exp (2 * π * (radius i * |cos (2 * π * t)| +
        (1 / 2 + radius i * sin (2 * π * t) - radius i * |cos (2 * π * t)|))) =
          Circle.exp (2 * π * (1 / 2 + radius i * sin (2 * π * t)))
      congr 1
      ring
  · have h1 : 0 < cos (2 * π * t) := cos_pos_of_mem_Ioo
      ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
    have h2 : |cos (2 * π * t)| ≤ 1 := abs_cos_le_one _
    have h3 : 0 < |cos (2 * π * t)| := abs_pos.2 h1.ne'
    have h4 := neg_one_le_sin (2 * π * t)
    have h5 := sin_le_one (2 * π * t)
    fin_cases j
    · change 0 < 1 / 2 - radius i * sin (2 * π * t)
      nlinarith
    · change 0 < radius i * |cos (2 * π * t)|
      positivity
    · change 0 < 1 / 2 + radius i * sin (2 * π * t) - radius i * |cos (2 * π * t)|
      nlinarith
  · have h1 : 2 * π * (-1 / 4) = -(π / 2) := by ring
    change ![_, _, _] = _
    rw [h1, sin_neg, cos_neg, sin_pi_div_two, cos_pi_div_two]
    simp [sub_eq_add_neg]
  · have h1 : 2 * π * (1 / 4) = π / 2 := by ring
    change ![_, _, _] = _
    rw [h1, sin_pi_div_two, cos_pi_div_two]
    simp

/-- The squared distance of a point of the second triangle from the centre of the circles. -/
noncomputable def sqDist (x : idealTriangle) : ℝ :=
  (x : Fin 3 → ℝ) 1 ^ 2 + ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 - 1 / 2) ^ 2

/-- The squared distance from the centre is continuous. -/
theorem continuous_sqDist : Continuous sqDist := by
  have h (j : Fin 3) : Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) j :=
    (continuous_apply j).comp continuous_subtype_val
  exact ((h 1).pow 2).add ((((h 1).add (h 2)).sub continuous_const).pow 2)

/-- The right half of a circle lies at the distance of its radius from the centre. -/
theorem sqDist_passage (i : Bool) (t : ℝ) : sqDist (passage i t) = radius i ^ 2 := by
  have h : sqDist (passage i t) = (radius i * |cos (2 * π * t)|) ^ 2 +
      (radius i * |cos (2 * π * t)| +
        (1 / 2 + radius i * sin (2 * π * t) - radius i * |cos (2 * π * t)|) - 1 / 2) ^ 2 := rfl
  rw [h, mul_pow, sq_abs]
  linear_combination radius i ^ 2 * sin_sq_add_cos_sq (2 * π * t)

/-- The right half of a circle is a simple arc. -/
theorem injOn_passage (i : Bool) : InjOn (passage i) (Icc (-1 / 4) (1 / 4)) := by
  intro s hs t ht h
  have h1 : 1 / 2 - radius i * sin (2 * π * s) = 1 / 2 - radius i * sin (2 * π * t) :=
    congrFun (congrArg Subtype.val h) 0
  have h2 : sin (2 * π * s) = sin (2 * π * t) :=
    mul_left_cancel₀ (radius_bounds i).1.ne' (sub_right_injective h1)
  have h3 : ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), 2 * π * t ∈ Icc (-(π / 2)) (π / 2) := fun t ht =>
    ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩
  exact mul_left_cancel₀ two_pi_pos.ne' (injOn_sin (h3 s hs) (h3 t ht) h2)

/-- The points of the second triangle at the distance of the radius from the centre lie on the right
half of the circle. -/
theorem mem_image_passage {i : Bool} {x : idealTriangle} (h : sqDist x = radius i ^ 2) :
    x ∈ passage i '' Icc (-1 / 4) (1 / 4) := by
  obtain ⟨r1, r2⟩ := radius_bounds i
  set u := (x : Fin 3 → ℝ) 1 / radius i with hu
  set v := ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 - 1 / 2) / radius i with hv
  have hu' : (x : Fin 3 → ℝ) 1 = radius i * u := by rw [hu, mul_div_cancel₀ _ r1.ne']
  have hv' : (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 - 1 / 2 = radius i * v := by
    rw [hv, mul_div_cancel₀ _ r1.ne']
  have h1 : u ^ 2 + v ^ 2 = 1 := by
    rw [sqDist, hu', ← hu', hv', hu', mul_pow, mul_pow, ← mul_add] at h
    exact mul_left_cancel₀ (pow_pos r1 2).ne' (h.trans (mul_one _).symm)
  have hu0 : 0 ≤ u := div_nonneg (x.2.1.1 1) r1.le
  have hv1 : -1 ≤ v ∧ v ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have h2 : 2 * π * (arcsin v / (2 * π)) = arcsin v := mul_div_cancel₀ _ two_pi_pos.ne'
  refine ⟨arcsin v / (2 * π), ⟨?_, ?_⟩, Subtype.ext (funext fun j => ?_)⟩
  · rw [le_div_iff₀ two_pi_pos]
    linarith [neg_pi_div_two_le_arcsin v]
  · rw [div_le_iff₀ two_pi_pos]
    linarith [arcsin_le_pi_div_two v]
  · have hs : sin (2 * π * (arcsin v / (2 * π))) = v := by rw [h2, sin_arcsin hv1.1 hv1.2]
    have hc : |cos (2 * π * (arcsin v / (2 * π)))| = u := by
      rw [h2, cos_arcsin, show 1 - v ^ 2 = u ^ 2 by linarith, sqrt_sq hu0, abs_of_nonneg hu0]
    have h3 := x.2.1.2
    rw [Fin.sum_univ_three] at h3
    change ![1 / 2 - radius i * sin (2 * π * (arcsin v / (2 * π))),
      radius i * |cos (2 * π * (arcsin v / (2 * π)))|, 1 / 2 +
        radius i * sin (2 * π * (arcsin v / (2 * π))) -
          radius i * |cos (2 * π * (arcsin v / (2 * π)))|] j = (x : Fin 3 → ℝ) j
    rw [hs, hc, ← hu', ← hv']
    fin_cases j
    · change 1 / 2 - _ = (x : Fin 3 → ℝ) 0
      linarith
    · rfl
    · change 1 / 2 + _ - _ = (x : Fin 3 → ℝ) 2
      ring

/-- **The half disc.** In the complement of the right half of a circle, the component of a point at
a smaller distance from the centre consists of the points at a smaller distance. -/
theorem mem_connectedComponentIn_iff {i : Bool} {x y : idealTriangle}
    (hx : sqDist x < radius i ^ 2) :
    y ∈ connectedComponentIn (passage i '' Icc (-1 / 4) (1 / 4))ᶜ x ↔
      sqDist y < radius i ^ 2 := by
  have hxm : x ∈ (passage i '' Icc (-1 / 4) (1 / 4))ᶜ := by
    rintro ⟨t, -, rfl⟩
    exact hx.ne (sqDist_passage i t)
  constructor
  · intro hy
    by_contra h
    obtain ⟨z, hz, hz'⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hxm) hy continuous_sqDist.continuousOn ⟨hx.le, not_lt.1 h⟩
    exact connectedComponentIn_subset _ _ hz (mem_image_passage hz')
  · intro hy
    have hD : IsPreconnected {z : idealTriangle | sqDist z < radius i ^ 2} := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      refine Convex.isPreconnected ?_
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
      refine ⟨⟨a • (z : Fin 3 → ℝ) + b • (w : Fin 3 → ℝ), convex_idealTriangle z.2 w.2 ha hb hab⟩,
        ?_, rfl⟩
      change (a * (z : Fin 3 → ℝ) 1 + b * (w : Fin 3 → ℝ) 1) ^ 2 +
        (a * (z : Fin 3 → ℝ) 1 + b * (w : Fin 3 → ℝ) 1 +
          (a * (z : Fin 3 → ℝ) 2 + b * (w : Fin 3 → ℝ) 2) - 1 / 2) ^ 2 < _
      have hz' : (z : Fin 3 → ℝ) 1 ^ 2 + ((z : Fin 3 → ℝ) 1 + (z : Fin 3 → ℝ) 2 - 1 / 2) ^ 2 <
        radius i ^ 2 := hz
      have hw' : (w : Fin 3 → ℝ) 1 ^ 2 + ((w : Fin 3 → ℝ) 1 + (w : Fin 3 → ℝ) 2 - 1 / 2) ^ 2 <
        radius i ^ 2 := hw
      have h1 : a * _ + b * _ < radius i ^ 2 := convex_Iio (radius i ^ 2) hz' hw' ha hb hab
      have h2 : 0 ≤ a * b * (((z : Fin 3 → ℝ) 1 - (w : Fin 3 → ℝ) 1) ^ 2 +
        ((z : Fin 3 → ℝ) 1 + (z : Fin 3 → ℝ) 2 - ((w : Fin 3 → ℝ) 1 + (w : Fin 3 → ℝ) 2)) ^ 2) := by
        positivity
      obtain rfl : b = 1 - a := by linarith
      refine lt_of_le_of_lt ?_ h1
      linear_combination h2
    refine hD.subset_connectedComponentIn hx ?_ hy
    rintro z hz ⟨t, -, rfl⟩
    exact (show sqDist (passage i t) < radius i ^ 2 from hz).ne (sqDist_passage i t)

/-- The radii of two circles inside the half disc that the larger circle cuts off. -/
noncomputable def dotRadius (i : Bool) : ℝ :=
  if i then 1 / 16 else 1 / 64

/-- The radii are positive and at most `1 / 16`. -/
theorem dotRadius_bounds (i : Bool) : 0 < dotRadius i ∧ dotRadius i ≤ 1 / 16 := by
  cases i <;> norm_num [dotRadius]

/-- Two circles inside the half disc that the larger circle cuts off the second triangle.  One of
them touches the longitude, the other one does not meet it. -/
noncomputable def dots (i : Bool) : ℝ → puncturedTorus :=
  angleCurve (fun t => 1 / 16 + dotRadius i * cos (2 * π * t))
    (fun t => 1 / 2 + dotRadius i * sin (2 * π * t))
    fun t => exp_ne_one ⟨1 / 2 + dotRadius i * sin (2 * π * t), by
      obtain ⟨h1, h2⟩ := dotRadius_bounds i
      have h3 := neg_one_le_sin (2 * π * t)
      have h4 := sin_le_one (2 * π * t)
      constructor <;> nlinarith⟩

/-- The point of the second triangle over the time `t` of such a circle. -/
noncomputable def dotPassage (i : Bool) (t : ℝ) : idealTriangle :=
  ⟨![1 / 2 - dotRadius i * sin (2 * π * t), 1 / 16 + dotRadius i * cos (2 * π * t),
      7 / 16 + dotRadius i * sin (2 * π * t) - dotRadius i * cos (2 * π * t)], by
    obtain ⟨h1, h2⟩ := dotRadius_bounds i
    have h3 := neg_one_le_sin (2 * π * t)
    have h4 := sin_le_one (2 * π * t)
    have h5 := neg_one_le_cos (2 * π * t)
    have h6 := cos_le_one (2 * π * t)
    refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_three]; ring⟩, fun i => ne_of_lt ?_⟩ <;>
      fin_cases i <;> simp <;> nlinarith⟩

/-- These circles run in the second triangle. -/
theorem faceMap_dotPassage (i : Bool) (t : ℝ) :
    IdealTriangulation.puncturedTorus.faceMap 1 (dotPassage i t) = dots i t := by
  refine Subtype.ext ?_
  rw [IdealTriangulation.puncturedTorus_faceMap_coe, IdealTriangulation.torusMap_one]
  refine Prod.ext rfl ?_
  change Circle.exp (2 * π * (1 / 16 + dotRadius i * cos (2 * π * t) + (7 / 16 +
    dotRadius i * sin (2 * π * t) - dotRadius i * cos (2 * π * t)))) =
      Circle.exp (2 * π * (1 / 2 + dotRadius i * sin (2 * π * t)))
  congr 1
  ring

/-- The circle that touches the longitude has a passage with both ends at one point. -/
theorem dotPassage_spec :
    ContinuousOn (dotPassage true) (Icc (-1 / 2) (1 / 2)) ∧
      (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∀ j, 0 < (dotPassage true t : Fin 3 → ℝ) j) ∧
      (dotPassage true (-1 / 2) : Fin 3 → ℝ) = ![1 / 2, 0, 1 / 2] ∧
      (dotPassage true (1 / 2) : Fin 3 → ℝ) = ![1 / 2, 0, 1 / 2] := by
  refine ⟨?_, fun t ht j => ?_, ?_, ?_⟩
  · refine (Continuous.subtype_mk (continuous_pi fun j => ?_) _).continuousOn
    fin_cases j <;> simp <;> fun_prop
  · have h1 : -1 < cos (2 * π * t) := by
      rw [← cos_pi, ← cos_abs (2 * π * t)]
      refine cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl (abs_lt.2 ⟨?_, ?_⟩) <;>
        nlinarith [ht.1, ht.2, pi_pos]
    have h2 := cos_le_one (2 * π * t)
    have h3 := neg_one_le_sin (2 * π * t)
    have h4 := sin_le_one (2 * π * t)
    have h5 : dotRadius true = 1 / 16 := rfl
    fin_cases j
    · change 0 < 1 / 2 - dotRadius true * sin (2 * π * t)
      rw [h5]
      linarith
    · change 0 < 1 / 16 + dotRadius true * cos (2 * π * t)
      rw [h5]
      linarith
    · change 0 < 7 / 16 + dotRadius true * sin (2 * π * t) - dotRadius true * cos (2 * π * t)
      rw [h5]
      linarith
  all_goals
    have h5 : dotRadius true = 1 / 16 := rfl
    change ![_, _, _] = _
  · rw [show 2 * π * (-1 / 2) = -π by ring, sin_neg, cos_neg, sin_pi, cos_pi, h5]
    norm_num
  · rw [show 2 * π * (1 / 2) = π by ring, sin_pi, cos_pi, h5]
    norm_num

/-- The smaller of these circles does not meet the longitude. -/
theorem dots_ne {t : ℝ} {x : idealTriangle} (hx : (x : Fin 3 → ℝ) 1 = 0) :
    dots false t ≠ IdealTriangulation.puncturedTorus.faceMap 1 x := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [IdealTriangulation.puncturedTorus_faceMap_coe, IdealTriangulation.torusMap_one] at h1
  have h2 : Circle.exp (2 * π * (1 / 16 + 1 / 64 * cos (2 * π * t))) =
      Circle.exp (2 * π * (x : Fin 3 → ℝ) 1) := congrArg Prod.fst h1
  have hc := neg_one_le_cos (2 * π * t)
  have hc' := cos_le_one (2 * π * t)
  have h3 := eq_of_abs_sub_lt_one h2 (by
    rw [hx, sub_zero, abs_lt]
    constructor <;> linarith)
  linarith

/-- A point of the second triangle on one of the circles, at a distance of less than `1 / 2` from
the centre, lies at the distance of the radius. -/
theorem sqDist_eq_of_circles_eq {i : Bool} {t : ℝ} {x : idealTriangle} (hx : sqDist x < 1 / 4)
    (h : circles i t = IdealTriangulation.puncturedTorus.faceMap 1 x) :
    sqDist x = radius i ^ 2 := by
  obtain ⟨r1, r2⟩ := radius_bounds i
  have h1 := congrArg Subtype.val h
  rw [IdealTriangulation.puncturedTorus_faceMap_coe, IdealTriangulation.torusMap_one] at h1
  have h2 : Circle.exp (2 * π * (radius i * cos (2 * π * t))) =
      Circle.exp (2 * π * (x : Fin 3 → ℝ) 1) := congrArg Prod.fst h1
  have h3 : Circle.exp (2 * π * (1 / 2 + radius i * sin (2 * π * t))) =
      Circle.exp (2 * π * ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2)) := congrArg Prod.snd h1
  have hc := neg_one_le_cos (2 * π * t)
  have hc' := cos_le_one (2 * π * t)
  have hs := neg_one_le_sin (2 * π * t)
  have hs' := sin_le_one (2 * π * t)
  have hx1 := x.2.1.1 1
  have hx2 : (x : Fin 3 → ℝ) 1 < 1 / 2 ∧
      |(x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 - 1 / 2| < 1 / 2 := by
    unfold sqDist at hx
    exact ⟨by nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 - 1 / 2)],
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 1)]) (by norm_num)⟩
  have h4 := eq_of_abs_sub_lt_one h2 (by
    rw [abs_lt]
    constructor <;> nlinarith)
  have h5 := abs_lt.1 hx2.2
  have h6 := eq_of_abs_sub_lt_one h3 (by
    rw [abs_lt]
    constructor <;> nlinarith)
  rw [sqDist, ← h4, h4, ← h6, ← h4]
  linear_combination radius i ^ 2 * sin_sq_add_cos_sq (2 * π * t)

end Published2.NormalCurve.Concentric
