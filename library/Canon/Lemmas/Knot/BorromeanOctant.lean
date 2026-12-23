/-
A closed octant of the 3-sphere is a cube on which the Borromean arcs are three skew edges.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Group
import Canon.Lemmas.Knot.BorromeanCurve
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# An octant of the 3-sphere as a cube

The octant of the unit sphere of `ℝ⁴` on which the first three coordinates are not negative is
homeomorphic to the unit cube, by a map under which the face `x_i = 0` of the octant is the
union of the two faces `c (i + 2) = 0` and `c i = 1` of the cube and the arcs of the three curves
`Knot.borromeanCurve` in the octant are the three skew edges of the cube.

The map sends the point `c` of the cube to the point of the sphere with last coordinate
`w = (2 (c 0 + c 1 + c 2) - 3) / 3` and with the squares of the first three coordinates
proportional to the numbers `c (i + 2) * (1 - c i)`.

* `Knot.BorromeanOctant.point`: the map.
* `Knot.BorromeanOctant.eq_of_weight_eq_mul`: the sign argument for injectivity.
* `Knot.BorromeanOctant.triangle_subset_image`: on each level of the sum of the coordinates the
  ratios of the three numbers take every value, by invariance of domain in the plane.
* `Knot.exists_homeomorph_cube_octant`: the homeomorphism.
-/

open Metric Set Filter Topology Hyperbolic.Borromean

noncomputable section

namespace Knot

namespace BorromeanOctant

/-- The number `c (i + 2) * (1 - c i)` attached to the point `c` and the index `i`: it vanishes
on the faces `c (i + 2) = 0` and `c i = 1` of the cube. -/
def weight (c : Fin 3 → ℝ) (i : Fin 3) : ℝ := c (i + 2) * (1 - c i)

/-- The sum of the three weights of a point. -/
def total (c : Fin 3 → ℝ) : ℝ := weight c 0 + weight c 1 + weight c 2

/-- The last coordinate of the image of `c`: the sum of the coordinates of `c`, rescaled from
`[0, 3]` to `[-1, 1]`. -/
def height (c : Fin 3 → ℝ) : ℝ := (2 * (c 0 + c 1 + c 2) - 3) / 3

/-- The square of the coordinate `i` of the image of `c`: the share of the weight `i` in
`1 - height c ^ 2`. -/
def share (c : Fin 3 → ℝ) (i : Fin 3) : ℝ := (1 - height c ^ 2) * (weight c i / total c)

/-- The image of the point `c` of the cube in `ℝ⁴`. -/
def point (c : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.sqrt (share c 0), Real.sqrt (share c 1), Real.sqrt (share c 2), height c]

/-- The weight `0` of a point in coordinates. -/
theorem weight_zero (c : Fin 3 → ℝ) : weight c 0 = c 2 * (1 - c 0) := rfl

/-- The weight `1` of a point in coordinates. -/
theorem weight_one (c : Fin 3 → ℝ) : weight c 1 = c 0 * (1 - c 1) := rfl

/-- The weight `2` of a point in coordinates. -/
theorem weight_two (c : Fin 3 → ℝ) : weight c 2 = c 1 * (1 - c 2) := rfl

/-- A point lies in the unit cube when each of its coordinates lies between `0` and `1`. -/
theorem mem_cube_iff {c : Fin 3 → ℝ} : c ∈ cube ↔ ∀ i, 0 ≤ c i ∧ c i ≤ 1 := by
  simp [cube, Set.mem_Icc, Pi.le_def, forall_and]

/-- The weights of a point of the cube are not negative. -/
theorem weight_nonneg {c : Fin 3 → ℝ} (hc : c ∈ cube) (i : Fin 3) : 0 ≤ weight c i :=
  mul_nonneg (mem_cube_iff.1 hc _).1 (sub_nonneg.2 (mem_cube_iff.1 hc _).2)

/-- The total weight of a point of the cube is not negative. -/
theorem total_nonneg {c : Fin 3 → ℝ} (hc : c ∈ cube) : 0 ≤ total c :=
  add_nonneg (add_nonneg (weight_nonneg hc 0) (weight_nonneg hc 1)) (weight_nonneg hc 2)

/-- The total weight bounds the product `s (3 - s)`, `s` the sum of the coordinates. -/
theorem sum_mul_le_total (c : Fin 3 → ℝ) :
    (c 0 + c 1 + c 2) * (3 - (c 0 + c 1 + c 2)) ≤ 3 * total c := by
  rw [total, weight_zero, weight_one, weight_two]
  nlinarith [sq_nonneg (c 0 - c 1), sq_nonneg (c 1 - c 2), sq_nonneg (c 2 - c 0)]

/-- The number `1 - height c ^ 2` in terms of the sum of the coordinates. -/
theorem one_sub_height_sq (c : Fin 3 → ℝ) :
    1 - height c ^ 2 = 4 / 9 * ((c 0 + c 1 + c 2) * (3 - (c 0 + c 1 + c 2))) := by
  rw [height]
  ring

/-- On the cube the height lies between `-1` and `1`. -/
theorem one_sub_height_sq_nonneg {c : Fin 3 → ℝ} (hc : c ∈ cube) : 0 ≤ 1 - height c ^ 2 := by
  have h := mem_cube_iff.1 hc
  rw [one_sub_height_sq]
  have h1 : 0 ≤ c 0 + c 1 + c 2 := by linarith [(h 0).1, (h 1).1, (h 2).1]
  have h2 : 0 ≤ 3 - (c 0 + c 1 + c 2) := by linarith [(h 0).2, (h 1).2, (h 2).2]
  positivity

/-- The number `1 - height c ^ 2` is bounded by a multiple of the total weight. -/
theorem one_sub_height_sq_le (c : Fin 3 → ℝ) : 1 - height c ^ 2 ≤ 4 / 3 * total c := by
  rw [one_sub_height_sq]
  linarith [sum_mul_le_total c]

/-- Away from the two corners `0` and `1` of the cube the total weight is positive. -/
theorem total_pos {c : Fin 3 → ℝ} (h0 : 0 < c 0 + c 1 + c 2) (h3 : c 0 + c 1 + c 2 < 3) :
    0 < total c := by
  have h := sum_mul_le_total c
  have : 0 < (c 0 + c 1 + c 2) * (3 - (c 0 + c 1 + c 2)) := mul_pos h0 (by linarith)
  linarith

/-- The part of a weight in the total weight is not negative on the cube. -/
theorem weight_div_total_nonneg {c : Fin 3 → ℝ} (hc : c ∈ cube) (i : Fin 3) :
    0 ≤ weight c i / total c :=
  div_nonneg (weight_nonneg hc i) (total_nonneg hc)

/-- On the cube each weight is at most the total weight. -/
theorem weight_le_total {c : Fin 3 → ℝ} (hc : c ∈ cube) (i : Fin 3) : weight c i ≤ total c := by
  have h0 := weight_nonneg hc 0
  have h1 := weight_nonneg hc 1
  have h2 := weight_nonneg hc 2
  rw [total]
  fin_cases i <;> simp <;> linarith

/-- The shares of a point of the cube are not negative. -/
theorem share_nonneg {c : Fin 3 → ℝ} (hc : c ∈ cube) (i : Fin 3) : 0 ≤ share c i :=
  mul_nonneg (one_sub_height_sq_nonneg hc) (weight_div_total_nonneg hc i)

/-- On the cube each share is at most `1 - height c ^ 2`. -/
theorem share_le {c : Fin 3 → ℝ} (hc : c ∈ cube) (i : Fin 3) :
    share c i ≤ 1 - height c ^ 2 := by
  have h := div_le_one_of_le₀ (weight_le_total hc i) (total_nonneg hc)
  have h' := one_sub_height_sq_nonneg hc
  rw [share]
  nlinarith

/-- The three shares add up to `1 - height c ^ 2`. -/
theorem share_sum {c : Fin 3 → ℝ} (hc : c ∈ cube) :
    share c 0 + share c 1 + share c 2 = 1 - height c ^ 2 := by
  by_cases hQ : total c = 0
  · have h1 := one_sub_height_sq_le c
    have h2 := one_sub_height_sq_nonneg hc
    have h3 : 1 - height c ^ 2 = 0 := by
      rw [hQ] at h1
      linarith
    simp [share, h3]
  · simp only [share]
    rw [← mul_add, ← mul_add, ← add_div, ← add_div, ← total, div_self hQ, mul_one]

/-- The image of a point of the cube lies on the unit sphere. -/
theorem norm_point {c : Fin 3 → ℝ} (hc : c ∈ cube) : ‖point c‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.sqrt_eq_one]
  simp only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (share_nonneg hc 0), Real.sq_sqrt (share_nonneg hc 1),
    Real.sq_sqrt (share_nonneg hc 2), share_sum hc]
  ring

/-- The last coordinate of the image is the height. -/
theorem point_apply_three (c : Fin 3 → ℝ) : point c 3 = height c := by
  simp [point]

/-- Each of the first three coordinates of the image is the square root of a share. -/
theorem point_apply_castSucc (c : Fin 3 → ℝ) (i : Fin 3) :
    point c i.castSucc = Real.sqrt (share c i) := by
  fin_cases i <;> simp [point]

/-- The height is a continuous function of the point. -/
theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

/-- Each weight is a continuous function of the point. -/
theorem continuous_weight (i : Fin 3) : Continuous fun c : Fin 3 → ℝ => weight c i := by
  unfold weight
  fun_prop

/-- The total weight is a continuous function of the point. -/
theorem continuous_total : Continuous total := by
  unfold total
  exact ((continuous_weight 0).add (continuous_weight 1)).add (continuous_weight 2)

/-- The shares are continuous on the cube, also at the two corners where the total weight
vanishes: there they are squeezed by `1 - height c ^ 2`. -/
theorem continuousOn_share (i : Fin 3) : ContinuousOn (fun c => share c i) cube := by
  intro c hc
  by_cases hQ : total c = 0
  · have h1 := one_sub_height_sq_le c
    have h2 := one_sub_height_sq_nonneg hc
    have h3 : 1 - height c ^ 2 = 0 := by
      rw [hQ] at h1
      linarith
    have h4 : share c i = 0 := by simp [share, h3]
    have h5 : Tendsto (fun c' => 1 - height c' ^ 2) (𝓝[cube] c) (𝓝 0) := by
      rw [← h3]
      exact ((continuous_const.sub (continuous_height.pow 2)).tendsto c).mono_left
        nhdsWithin_le_nhds
    rw [ContinuousWithinAt, h4]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
      (eventually_nhdsWithin_of_forall fun c' hc' => share_nonneg hc' i)
      (eventually_nhdsWithin_of_forall fun c' hc' => share_le hc' i)
  · refine ContinuousAt.continuousWithinAt ?_
    unfold share
    exact ((continuous_const.sub (continuous_height.pow 2)).continuousAt).mul
      (((continuous_weight i).continuousAt).div continuous_total.continuousAt hQ)

/-- The map of the cube to `ℝ⁴` is continuous. -/
theorem continuousOn_point : ContinuousOn point cube := by
  unfold point
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
  fin_cases j
  · exact Real.continuous_sqrt.comp_continuousOn (continuousOn_share 0)
  · exact Real.continuous_sqrt.comp_continuousOn (continuousOn_share 1)
  · exact Real.continuous_sqrt.comp_continuousOn (continuousOn_share 2)
  · exact continuous_height.continuousOn

/-- The sign argument: no point of the cube has its weights proportional to those of a point
with a larger first, a smaller second and a not larger third coordinate. -/
theorem false_of_lt_of_lt_of_le {X Y Z X' Y' Z' μ : ℝ} (hX : 0 ≤ X) (hY' : 0 ≤ Y')
    (hZ' : 0 ≤ Z') (hX' : X' ≤ 1) (hY : Y ≤ 1) (h1 : X < X') (h2 : Y' < Y)
    (h3 : Z' ≤ Z) (e0 : Z' * (1 - X') = μ * (Z * (1 - X)))
    (e1 : X' * (1 - Y') = μ * (X * (1 - Y))) (e2 : Y' * (1 - Z') = μ * (Y * (1 - Z))) :
    False := by
  have hq1 : X * (1 - Y) < X' * (1 - Y') := by nlinarith
  have hq1' : 0 ≤ X * (1 - Y) := mul_nonneg hX (by linarith)
  have hμ : 1 < μ := by
    by_contra hμ
    nlinarith
  have hq0' : 0 ≤ Z * (1 - X) := mul_nonneg (by linarith) (by linarith)
  have hq0 : Z * (1 - X) = 0 := by
    by_contra hne
    have hpos : 0 < Z * (1 - X) := lt_of_le_of_ne hq0' (Ne.symm hne)
    nlinarith
  have hZ0 : Z = 0 := by
    rcases mul_eq_zero.1 hq0 with h | h
    · exact h
    · linarith
  have hZ'0 : Z' = 0 := by linarith
  rw [hZ0, hZ'0] at e2
  nlinarith

/-- A point of the cube is determined by the sum of its coordinates and the ratios of its
three weights. -/
theorem eq_of_weight_eq_mul {c c' : Fin 3 → ℝ} (hc : c ∈ cube) (hc' : c' ∈ cube)
    (hs : c 0 + c 1 + c 2 = c' 0 + c' 1 + c' 2) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ i, weight c' i = μ * weight c i) : c = c' := by
  have hb := mem_cube_iff.1 hc
  have hb' := mem_cube_iff.1 hc'
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  rw [weight_zero, weight_zero] at e0
  rw [weight_one, weight_one] at e1
  rw [weight_two, weight_two] at e2
  have hμ' : 0 < μ⁻¹ := inv_pos.2 hμ
  have e0' : c 2 * (1 - c 0) = μ⁻¹ * (c' 2 * (1 - c' 0)) := by
    rw [e0, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  have e1' : c 0 * (1 - c 1) = μ⁻¹ * (c' 0 * (1 - c' 1)) := by
    rw [e1, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  have e2' : c 1 * (1 - c 2) = μ⁻¹ * (c' 1 * (1 - c' 2)) := by
    rw [e2, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
  have key : c 0 = c' 0 ∧ c 1 = c' 1 ∧ c 2 = c' 2 := by
    rcases lt_trichotomy (c 0) (c' 0) with h0 | h0 | h0 <;>
    rcases lt_trichotomy (c 1) (c' 1) with h1 | h1 | h1 <;>
    rcases lt_trichotomy (c 2) (c' 2) with h2 | h2 | h2 <;>
    first
    | exact ⟨h0, h1, h2⟩
    | (exfalso; linarith)
    | exact (false_of_lt_of_lt_of_le (hb 0).1 (hb' 1).1 (hb' 2).1 (hb' 0).2 (hb 1).2
        (by linarith) (by linarith) (by linarith) e0 e1 e2).elim
    | exact (false_of_lt_of_lt_of_le (hb 1).1 (hb' 2).1 (hb' 0).1 (hb' 1).2 (hb 2).2
        (by linarith) (by linarith) (by linarith) e1 e2 e0).elim
    | exact (false_of_lt_of_lt_of_le (hb 2).1 (hb' 0).1 (hb' 1).1 (hb' 2).2 (hb 0).2
        (by linarith) (by linarith) (by linarith) e2 e0 e1).elim
    | exact (false_of_lt_of_lt_of_le (hb' 0).1 (hb 1).1 (hb 2).1 (hb 0).2 (hb' 1).2
        (by linarith) (by linarith) (by linarith) e0' e1' e2').elim
    | exact (false_of_lt_of_lt_of_le (hb' 1).1 (hb 2).1 (hb 0).1 (hb 1).2 (hb' 2).2
        (by linarith) (by linarith) (by linarith) e1' e2' e0').elim
    | exact (false_of_lt_of_lt_of_le (hb' 2).1 (hb 0).1 (hb 1).1 (hb 2).2 (hb' 0).2
        (by linarith) (by linarith) (by linarith) e2' e0' e1').elim
  funext i
  fin_cases i
  · exact key.1
  · exact key.2.1
  · exact key.2.2

/-- On the cube, a point with sum of coordinates `0` is the corner `0`. -/
theorem eq_zero_of_sum_eq_zero {c : Fin 3 → ℝ} (hc : c ∈ cube) (h : c 0 + c 1 + c 2 = 0)
    (j : Fin 3) : c j = 0 := by
  have hb := mem_cube_iff.1 hc
  fin_cases j <;> simp <;> linarith [(hb 0).1, (hb 1).1, (hb 2).1]

/-- On the cube, a point with sum of coordinates `3` is the corner `1`. -/
theorem eq_one_of_sum_eq_three {c : Fin 3 → ℝ} (hc : c ∈ cube) (h : c 0 + c 1 + c 2 = 3)
    (j : Fin 3) : c j = 1 := by
  have hb := mem_cube_iff.1 hc
  fin_cases j <;> simp <;> linarith [(hb 0).2, (hb 1).2, (hb 2).2]

/-- The map of the cube to `ℝ⁴` is injective: the height gives the sum of the coordinates
and the shares give the ratios of the weights. -/
theorem point_injOn : InjOn point cube := by
  intro c hc c' hc' h
  have hw : height c = height c' := by
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    simpa only [point_apply_three] using h3
  have hs : c 0 + c 1 + c 2 = c' 0 + c' 1 + c' 2 := by
    unfold height at hw
    linarith
  have hsh : ∀ i, share c i = share c' i := by
    intro i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.castSucc) h
    simp only [point_apply_castSucc] at hi
    exact (Real.sqrt_inj (share_nonneg hc i) (share_nonneg hc' i)).1 hi
  have hb := mem_cube_iff.1 hc
  have h0 : 0 ≤ c 0 + c 1 + c 2 := by linarith [(hb 0).1, (hb 1).1, (hb 2).1]
  have h3 : c 0 + c 1 + c 2 ≤ 3 := by linarith [(hb 0).2, (hb 1).2, (hb 2).2]
  rcases h0.eq_or_lt with h0 | h0
  · funext j
    rw [eq_zero_of_sum_eq_zero hc h0.symm j, eq_zero_of_sum_eq_zero hc' (hs ▸ h0.symm) j]
  rcases h3.eq_or_lt with h3 | h3
  · funext j
    rw [eq_one_of_sum_eq_three hc h3 j, eq_one_of_sum_eq_three hc' (hs ▸ h3) j]
  have hQ : 0 < total c := total_pos h0 h3
  have hQ' : 0 < total c' := total_pos (hs ▸ h0) (hs ▸ h3)
  have hpos : 0 < 1 - height c ^ 2 := by
    rw [one_sub_height_sq]
    exact mul_pos (by norm_num) (mul_pos h0 (by linarith))
  refine eq_of_weight_eq_mul hc hc' hs (div_pos hQ' hQ) fun i => ?_
  have hi := hsh i
  rw [share, share, ← hw] at hi
  have h2 : weight c i / total c = weight c' i / total c' := mul_left_cancel₀ hpos.ne' hi
  rw [div_eq_div_iff hQ.ne' hQ'.ne'] at h2
  field_simp
  linarith

/-- The weight `i` vanishes exactly on the planes `c (i + 2) = 0` and `c i = 1`. -/
theorem weight_eq_zero_iff (c : Fin 3 → ℝ) (i : Fin 3) :
    weight c i = 0 ↔ (c (i + 2) = 0 ∨ c i = 1) := by
  rw [weight, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The coordinate `i` of the image of a point of the cube vanishes exactly on the faces
`c (i + 2) = 0` and `c i = 1`. -/
theorem point_apply_castSucc_eq_zero_iff {c : Fin 3 → ℝ} (hc : c ∈ cube) (i : Fin 3) :
    point c i.castSucc = 0 ↔ (c (i + 2) = 0 ∨ c i = 1) := by
  rw [point_apply_castSucc, Real.sqrt_eq_zero (share_nonneg hc i), ← weight_eq_zero_iff]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rw [one_sub_height_sq] at h
      rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      rcases mul_eq_zero.1 h with h | h
      · rw [weight, eq_zero_of_sum_eq_zero hc h (i + 2), zero_mul]
      · rw [weight, eq_one_of_sum_eq_three hc (by linarith) i, sub_self, mul_zero]
    · rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact le_antisymm (h ▸ weight_le_total hc i) (weight_nonneg hc i)
  · intro h
    rw [share, h, zero_div, mul_zero]

/-- The point of the skew edge `i` of the cube at which the coordinate `i + 1` is `u`. -/
def skewPoint (i : Fin 3) (u : ℝ) : Fin 3 → ℝ :=
  fun j => if j = i then 1 else if j = i + 1 then u else 0

/-- The points of a skew edge with coordinate between `0` and `1` lie in the cube. -/
theorem skewPoint_mem_cube (i : Fin 3) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    skewPoint i u ∈ cube := by
  rw [mem_cube_iff]
  intro j
  unfold skewPoint
  split_ifs <;> constructor <;> linarith

/-- The points `skewPoint i u` lie on the skew edges. -/
theorem skewPoint_mem_skewEdges (i : Fin 3) (u : ℝ) : skewPoint i u ∈ skewEdges := by
  refine ⟨i, ?_, ?_⟩
  · fin_cases i <;> simp [skewPoint]
  · simp [skewPoint]

/-- A point of the skew edge `i` is the point `skewPoint i u`, with `u` its coordinate `i + 1`. -/
theorem eq_skewPoint {c : Fin 3 → ℝ} {i : Fin 3} (h2 : c (i + 2) = 0) (h1 : c i = 1) :
    c = skewPoint i (c (i + 1)) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp_all [skewPoint]

/-- The height of a point of the three curves is at most `1 / 3` in absolute value. -/
theorem borromeanHeight_sq_le (θ : ℝ) : borromeanHeight θ ^ 2 ≤ 1 / 9 := by
  have h := Real.cos_sq_le_one (2 * θ)
  unfold borromeanHeight
  nlinarith

/-- The three curves stay away from the axis of heights. -/
theorem borromeanRadius_pos (θ : ℝ) : 0 < borromeanRadius θ :=
  Real.sqrt_pos.2 (by linarith [borromeanHeight_sq_le θ])

/-- The image of the point of the skew edge `i` with coordinate `sin θ ^ 2` is the point of
parameter `θ` of the curve `i`, for `θ` in the first quadrant. -/
theorem point_skewPoint (i : Fin 3) {θ : ℝ} (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) :
    point (skewPoint i (Real.sin θ ^ 2)) = borromeanCurve i θ := by
  have hh : (2 * (1 + Real.sin θ ^ 2) - 3) / 3 = borromeanHeight θ := by
    rw [borromeanHeight, Real.cos_two_mul', Real.cos_sq']
    ring
  have hr : 0 ≤ 1 - borromeanHeight θ ^ 2 := by linarith [borromeanHeight_sq_le θ]
  have hcos : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
    rw [← Real.cos_sq', Real.sqrt_sq hc]
  have hsin : Real.sqrt (Real.sin θ ^ 2) = Real.sin θ := Real.sqrt_sq hs
  match i with
  | 0 =>
    have e0 : share (skewPoint 0 (Real.sin θ ^ 2)) 0 = 0 := by
      simp [share, weight, skewPoint]
    have e1 : share (skewPoint 0 (Real.sin θ ^ 2)) 1 =
        (1 - borromeanHeight θ ^ 2) * (1 - Real.sin θ ^ 2) := by
      simp [share, weight, total, height, skewPoint, ← hh]
    have e2 : share (skewPoint 0 (Real.sin θ ^ 2)) 2 =
        (1 - borromeanHeight θ ^ 2) * Real.sin θ ^ 2 := by
      simp [share, weight, total, height, skewPoint, ← hh]
    have e3 : height (skewPoint 0 (Real.sin θ ^ 2)) = borromeanHeight θ := by
      simp [height, skewPoint, ← hh]
    simp only [point, e0, e1, e2, e3, borromeanCurve, Real.sqrt_zero, Real.sqrt_mul hr, hcos,
      hsin, borromeanRadius]
  | 1 =>
    have e0 : share (skewPoint 1 (Real.sin θ ^ 2)) 0 =
        (1 - borromeanHeight θ ^ 2) * Real.sin θ ^ 2 := by
      simp [share, weight, total, height, skewPoint, ← hh]
    have e1 : share (skewPoint 1 (Real.sin θ ^ 2)) 1 = 0 := by
      simp [share, weight, skewPoint]
    have e2 : share (skewPoint 1 (Real.sin θ ^ 2)) 2 =
        (1 - borromeanHeight θ ^ 2) * (1 - Real.sin θ ^ 2) := by
      simp [share, weight, total, height, skewPoint, ← hh]
    have e3 : height (skewPoint 1 (Real.sin θ ^ 2)) = borromeanHeight θ := by
      simp [height, skewPoint, ← hh]
    simp only [point, e0, e1, e2, e3, borromeanCurve, Real.sqrt_zero, Real.sqrt_mul hr, hcos,
      hsin, borromeanRadius]
  | 2 =>
    have e3 : height (skewPoint 2 (Real.sin θ ^ 2)) = borromeanHeight θ := by
      rw [← hh]
      simp [height, skewPoint]
      ring
    have e0 : share (skewPoint 2 (Real.sin θ ^ 2)) 0 =
        (1 - borromeanHeight θ ^ 2) * (1 - Real.sin θ ^ 2) := by
      rw [share, e3]
      simp [weight, total, skewPoint]
    have e1 : share (skewPoint 2 (Real.sin θ ^ 2)) 1 =
        (1 - borromeanHeight θ ^ 2) * Real.sin θ ^ 2 := by
      rw [share, e3]
      simp [weight, total, skewPoint]
    have e2 : share (skewPoint 2 (Real.sin θ ^ 2)) 2 = 0 := by
      simp [share, weight, skewPoint]
    simp only [point, e0, e1, e2, e3, borromeanCurve, Real.sqrt_zero, Real.sqrt_mul hr, hcos,
      hsin, borromeanRadius]

/-- A point of the curve `i` with no negative coordinate has its parameter in the first
quadrant. -/
theorem cos_nonneg_and_sin_nonneg {c : Fin 3 → ℝ} {i : Fin 3} {θ : ℝ}
    (h : point c = borromeanCurve i θ) : 0 ≤ Real.cos θ ∧ 0 ≤ Real.sin θ := by
  have hr := borromeanRadius_pos θ
  have key : ∀ j : Fin 3, 0 ≤ borromeanCurve i θ j.castSucc := fun j => by
    rw [← h, point_apply_castSucc]
    exact Real.sqrt_nonneg _
  match i with
  | 0 =>
    have h1 := key 1
    have h2 := key 2
    simp only [borromeanCurve] at h1 h2
    exact ⟨nonneg_of_mul_nonneg_right (by simpa using h1) hr,
      nonneg_of_mul_nonneg_right (by simpa using h2) hr⟩
  | 1 =>
    have h1 := key 2
    have h2 := key 0
    simp only [borromeanCurve] at h1 h2
    exact ⟨nonneg_of_mul_nonneg_right (by simpa using h1) hr,
      nonneg_of_mul_nonneg_right (by simpa using h2) hr⟩
  | 2 =>
    have h1 := key 0
    have h2 := key 1
    simp only [borromeanCurve] at h1 h2
    exact ⟨nonneg_of_mul_nonneg_right (by simpa using h1) hr,
      nonneg_of_mul_nonneg_right (by simpa using h2) hr⟩

/-- The image of a point of the cube lies on one of the three curves exactly when the point
lies on a skew edge. -/
theorem exists_point_eq_borromeanCurve_iff {c : Fin 3 → ℝ} (hc : c ∈ cube) :
    (∃ i θ, point c = borromeanCurve i θ) ↔ c ∈ skewEdges := by
  constructor
  · rintro ⟨i, θ, h⟩
    obtain ⟨h1, h2⟩ := cos_nonneg_and_sin_nonneg h
    have hmem : skewPoint i (Real.sin θ ^ 2) ∈ cube :=
      skewPoint_mem_cube i (sq_nonneg _) (Real.sin_sq_le_one θ)
    rw [point_injOn hc hmem (h.trans (point_skewPoint i h1 h2).symm)]
    exact skewPoint_mem_skewEdges i _
  · rintro ⟨i, h2, h1⟩
    have hb := mem_cube_iff.1 hc (i + 1)
    have hu : Real.sqrt (c (i + 1)) ≤ 1 := Real.sqrt_le_one.2 hb.2
    have hsin : Real.sin (Real.arcsin (Real.sqrt (c (i + 1)))) = Real.sqrt (c (i + 1)) :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg (c (i + 1))]) hu
    refine ⟨i, Real.arcsin (Real.sqrt (c (i + 1))), ?_⟩
    rw [← point_skewPoint i (Real.cos_arcsin_nonneg _)
      (by rw [hsin]; exact Real.sqrt_nonneg _), hsin, Real.sq_sqrt hb.1, ← eq_skewPoint h2 h1]

/-! ### Surjectivity -/

/-- The point of the plane `c 0 + c 1 + c 2 = s` with first two coordinates `p`. -/
def levelPoint (s : ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, s - p.1 - p.2]

/-- The shares of the first two weights in the total weight, on the level `s`. -/
def ratio (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (weight (levelPoint s p) 0 / total (levelPoint s p),
    weight (levelPoint s p) 1 / total (levelPoint s p))

/-- The open unit cube. -/
def openCube : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ => Set.Ioo 0 1

/-- The open triangle of the pairs of positive numbers with sum less than `1`. -/
def triangle : Set (ℝ × ℝ) := {a | 0 < a.1 ∧ 0 < a.2 ∧ a.1 + a.2 < 1}

/-- A point lies in the open cube when each of its coordinates lies strictly between `0` and
`1`. -/
theorem mem_openCube_iff {c : Fin 3 → ℝ} : c ∈ openCube ↔ ∀ i, 0 < c i ∧ c i < 1 := by
  simp [openCube, Set.mem_pi]

/-- The open cube is open. -/
theorem isOpen_openCube : IsOpen openCube :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- The open cube lies in the cube. -/
theorem openCube_subset_cube : openCube ⊆ cube := fun _ hc =>
  mem_cube_iff.2 fun i => ⟨((mem_openCube_iff.1 hc) i).1.le, ((mem_openCube_iff.1 hc) i).2.le⟩

/-- In the open cube the three weights are positive. -/
theorem weight_pos {c : Fin 3 → ℝ} (hc : c ∈ openCube) (i : Fin 3) : 0 < weight c i :=
  mul_pos ((mem_openCube_iff.1 hc) _).1 (sub_pos.2 ((mem_openCube_iff.1 hc) _).2)

/-- On the boundary of the cube one of the three weights vanishes. -/
theorem exists_weight_eq_zero {c : Fin 3 → ℝ} (hc : c ∈ cube) (hc' : c ∉ openCube) :
    ∃ i, weight c i = 0 := by
  rw [mem_openCube_iff] at hc'
  obtain ⟨j, hj⟩ := not_forall.1 hc'
  have hb := mem_cube_iff.1 hc j
  rcases hb.1.eq_or_lt with h0 | h0
  · refine ⟨j + 1, (weight_eq_zero_iff c (j + 1)).2 (Or.inl ?_)⟩
    have e : j + 1 + 2 = j := by fin_cases j <;> rfl
    rw [e, ← h0]
  · exact ⟨j, (weight_eq_zero_iff c j).2 (Or.inr (le_antisymm hb.2 (not_lt.1 (not_and.1 hj h0))))⟩

/-- The point of a level is a continuous function of its first two coordinates. -/
theorem continuous_levelPoint (s : ℝ) : Continuous (levelPoint s) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [levelPoint] <;> fun_prop

/-- The coordinates of a point of the level `s` add up to `s`. -/
theorem levelPoint_sum (s : ℝ) (p : ℝ × ℝ) :
    levelPoint s p 0 + levelPoint s p 1 + levelPoint s p 2 = s := by
  simp [levelPoint]

/-- On a level strictly between the two corners the total weight is positive. -/
theorem total_levelPoint_pos {s : ℝ} (hs : 0 < s) (hs3 : s < 3) (p : ℝ × ℝ) :
    0 < total (levelPoint s p) :=
  total_pos (by rw [levelPoint_sum]; exact hs) (by rw [levelPoint_sum]; exact hs3)

/-- On a level strictly between the two corners the two ratios are continuous. -/
theorem continuous_ratio {s : ℝ} (hs : 0 < s) (hs3 : s < 3) : Continuous (ratio s) := by
  unfold ratio
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_weight 0).comp (continuous_levelPoint s)).div
      (continuous_total.comp (continuous_levelPoint s))
      fun p => (total_levelPoint_pos hs hs3 p).ne'
  · exact ((continuous_weight 1).comp (continuous_levelPoint s)).div
      (continuous_total.comp (continuous_levelPoint s))
      fun p => (total_levelPoint_pos hs hs3 p).ne'

/-- On a level the two ratios determine the point of the cube. -/
theorem injOn_ratio {s : ℝ} (hs : 0 < s) (hs3 : s < 3) :
    InjOn (ratio s) (levelPoint s ⁻¹' cube) := by
  intro p hp p' hp' h
  have hQ := total_levelPoint_pos hs hs3 p
  have hQ' := total_levelPoint_pos hs hs3 p'
  obtain ⟨e0, e1⟩ := Prod.mk.inj h
  rw [div_eq_div_iff hQ.ne' hQ'.ne'] at e0 e1
  have e2 : weight (levelPoint s p) 2 * total (levelPoint s p') =
      weight (levelPoint s p') 2 * total (levelPoint s p) := by
    have h1 : weight (levelPoint s p) 2 =
        total (levelPoint s p) - weight (levelPoint s p) 0 - weight (levelPoint s p) 1 := by
      rw [total]
      ring
    have h2 : weight (levelPoint s p') 2 =
        total (levelPoint s p') - weight (levelPoint s p') 0 - weight (levelPoint s p') 1 := by
      rw [total]
      ring
    rw [h1, h2]
    linarith
  have key : levelPoint s p = levelPoint s p' := by
    refine eq_of_weight_eq_mul hp hp' (by rw [levelPoint_sum, levelPoint_sum])
      (div_pos hQ' hQ) fun i => ?_
    rw [div_mul_eq_mul_div, eq_div_iff hQ.ne', mul_comm (total (levelPoint s p'))]
    match i with
    | 0 => exact e0.symm
    | 1 => exact e1.symm
    | 2 => exact e2.symm
  have k0 := congrFun key 0
  have k1 := congrFun key 1
  simp only [levelPoint, Matrix.cons_val_zero, Matrix.cons_val_one] at k0 k1
  exact Prod.ext k0 k1

/-- The part of a level that lies in the cube is compact. -/
theorem isCompact_level (s : ℝ) : IsCompact (levelPoint s ⁻¹' cube) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1)))
    (isClosed_Icc.preimage (continuous_levelPoint s)) fun p hp => ?_
  have h0 := mem_cube_iff.1 hp 0
  have h1 := mem_cube_iff.1 hp 1
  simp only [levelPoint, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨Prod.mk_le_mk.2 ⟨h0.1, h1.1⟩, Prod.mk_le_mk.2 ⟨h0.2, h1.2⟩⟩

/-- At a point of the open cube the two ratios lie in the open triangle. -/
theorem ratio_mem_triangle {s : ℝ} (hs : 0 < s) (hs3 : s < 3) {p : ℝ × ℝ}
    (hp : levelPoint s p ∈ openCube) : ratio s p ∈ triangle := by
  have hQ := total_levelPoint_pos hs hs3 p
  refine ⟨div_pos (weight_pos hp 0) hQ, div_pos (weight_pos hp 1) hQ, ?_⟩
  change weight (levelPoint s p) 0 / total (levelPoint s p) +
    weight (levelPoint s p) 1 / total (levelPoint s p) < 1
  rw [← add_div, div_lt_one hQ, total]
  linarith [weight_pos hp 2]

/-- At a point of the boundary of the cube the two ratios do not lie in the open triangle. -/
theorem ratio_notMem_triangle {s : ℝ} {p : ℝ × ℝ} (hp : levelPoint s p ∈ cube)
    (hp' : levelPoint s p ∉ openCube) : ratio s p ∉ triangle := by
  rintro ⟨h0, h1, h2⟩
  change 0 < weight (levelPoint s p) 0 / total (levelPoint s p) at h0
  change 0 < weight (levelPoint s p) 1 / total (levelPoint s p) at h1
  change weight (levelPoint s p) 0 / total (levelPoint s p) +
    weight (levelPoint s p) 1 / total (levelPoint s p) < 1 at h2
  have hQ : 0 < total (levelPoint s p) := by
    by_contra hQ
    rw [le_antisymm (not_lt.1 hQ) (total_nonneg hp), div_zero] at h0
    exact lt_irrefl _ h0
  obtain ⟨i, hi⟩ := exists_weight_eq_zero hp hp'
  fin_cases i
  · rw [show weight (levelPoint s p) 0 = 0 from hi, zero_div] at h0
    exact lt_irrefl _ h0
  · rw [show weight (levelPoint s p) 1 = 0 from hi, zero_div] at h1
    exact lt_irrefl _ h1
  · rw [← add_div, div_lt_one hQ, total, show weight (levelPoint s p) 2 = 0 from hi] at h2
    linarith

/-- The open triangle is convex. -/
theorem convex_triangle : Convex ℝ triangle := by
  rintro ⟨x1, x2⟩ ⟨hx1, hx2, hx3⟩ ⟨y1, y2⟩ ⟨hy1, hy2, hy3⟩ a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  change 0 < x1 at hx1
  change 0 < x2 at hx2
  change x1 + x2 < 1 at hx3
  change 0 < y1 at hy1
  change 0 < y2 at hy2
  change y1 + y2 < 1 at hy3
  refine ⟨?_, ?_, ?_⟩
  · change 0 < a * x1 + (1 - a) * y1
    rcases le_total x1 y1 with h | h <;> nlinarith
  · change 0 < a * x2 + (1 - a) * y2
    rcases le_total x2 y2 with h | h <;> nlinarith
  · change a * x1 + (1 - a) * y1 + (a * x2 + (1 - a) * y2) < 1
    rcases le_total (x1 + x2) (y1 + y2) with h | h <;> nlinarith

/-- On every level strictly between the two corners, the two ratios take every value of the
open triangle at a point of the open cube: the image is open by invariance of domain in the
plane, closed in the triangle by compactness, and the triangle is connected. -/
theorem triangle_subset_image {s : ℝ} (hs : 0 < s) (hs3 : s < 3) :
    triangle ⊆ ratio s '' (levelPoint s ⁻¹' openCube) := by
  have hUK : levelPoint s ⁻¹' openCube ⊆ levelPoint s ⁻¹' cube :=
    Set.preimage_mono openCube_subset_cube
  have hopen : IsOpen (ratio s '' (levelPoint s ⁻¹' openCube)) :=
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp) (by simp)
      (isOpen_openCube.preimage (continuous_levelPoint s)) (continuous_ratio hs hs3).continuousOn
      ((injOn_ratio hs hs3).mono hUK)
  have hclosed : IsClosed (ratio s '' (levelPoint s ⁻¹' cube)) :=
    ((isCompact_level s).image (continuous_ratio hs hs3)).isClosed
  have hsub : ∀ a ∈ triangle, a ∈ ratio s '' (levelPoint s ⁻¹' cube) →
      a ∈ ratio s '' (levelPoint s ⁻¹' openCube) := by
    rintro a ha ⟨p, hp, rfl⟩
    refine ⟨p, ?_, rfl⟩
    by_contra hp'
    exact ratio_notMem_triangle hp hp' ha
  have hmid : levelPoint s (s / 3, s / 3) ∈ openCube := by
    rw [mem_openCube_iff]
    intro i
    fin_cases i <;> simp [levelPoint] <;> constructor <;> linarith
  intro a ha
  by_contra hna
  obtain ⟨b, hb, hb1, hb2⟩ := convex_triangle.isPreconnected _ _ hopen hclosed.isOpen_compl
    (fun b hb => by
      by_cases h : b ∈ ratio s '' (levelPoint s ⁻¹' cube)
      · exact Or.inl (hsub b hb h)
      · exact Or.inr h)
    ⟨ratio s (s / 3, s / 3), ratio_mem_triangle hs hs3 hmid, _, hmid, rfl⟩
    ⟨a, ha, fun h => hna (hsub a ha h)⟩
  exact hb2 (Set.image_mono hUK hb1)

/-- The square of the norm of a vector of `ℝ⁴` is the sum of the squares of its coordinates. -/
theorem norm_sq_eq (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Every point of the sphere whose first three coordinates are positive is the image of a
point of the cube. -/
theorem exists_point_eq_of_pos {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (h0 : 0 < y 0)
    (h1 : 0 < y 1) (h2 : 0 < y 2) : ∃ c ∈ cube, point c = y := by
  have hn := norm_sq_eq y
  rw [hy, one_pow] at hn
  have hD : 0 < 1 - y 3 ^ 2 := by nlinarith
  have hw1 : -1 < y 3 := by nlinarith
  have hw2 : y 3 < 1 := by nlinarith
  have hs : 0 < 3 * (y 3 + 1) / 2 := by linarith
  have hs3 : 3 * (y 3 + 1) / 2 < 3 := by linarith
  have ha : (y 0 ^ 2 / (1 - y 3 ^ 2), y 1 ^ 2 / (1 - y 3 ^ 2)) ∈ triangle := by
    refine ⟨div_pos (by positivity) hD, div_pos (by positivity) hD, ?_⟩
    change y 0 ^ 2 / (1 - y 3 ^ 2) + y 1 ^ 2 / (1 - y 3 ^ 2) < 1
    rw [← add_div, div_lt_one hD]
    nlinarith
  obtain ⟨p, hp, hpa⟩ := triangle_subset_image hs hs3 ha
  have hQ := total_levelPoint_pos hs hs3 p
  obtain ⟨e0, e1⟩ := Prod.mk.inj hpa
  have hh : height (levelPoint (3 * (y 3 + 1) / 2) p) = y 3 := by
    rw [height, levelPoint_sum]
    ring
  have e2 : weight (levelPoint (3 * (y 3 + 1) / 2) p) 2 /
      total (levelPoint (3 * (y 3 + 1) / 2) p) = y 2 ^ 2 / (1 - y 3 ^ 2) := by
    have h3 : weight (levelPoint (3 * (y 3 + 1) / 2) p) 2 /
        total (levelPoint (3 * (y 3 + 1) / 2) p) =
        1 - weight (levelPoint (3 * (y 3 + 1) / 2) p) 0 /
          total (levelPoint (3 * (y 3 + 1) / 2) p) -
        weight (levelPoint (3 * (y 3 + 1) / 2) p) 1 /
          total (levelPoint (3 * (y 3 + 1) / 2) p) := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← add_div, ← add_div, div_eq_one_iff_eq hQ.ne',
        total]
      ring
    rw [h3, e0, e1]
    field_simp
    linarith
  refine ⟨levelPoint (3 * (y 3 + 1) / 2) p, openCube_subset_cube hp, ?_⟩
  have hsh : ∀ i : Fin 3, Real.sqrt (share (levelPoint (3 * (y 3 + 1) / 2) p) i) =
      y i.castSucc := by
    intro i
    have hi : share (levelPoint (3 * (y 3 + 1) / 2) p) i = y i.castSucc ^ 2 := by
      rw [share, hh]
      match i with
      | 0 => rw [e0, mul_div_cancel₀ _ hD.ne']; rfl
      | 1 => rw [e1, mul_div_cancel₀ _ hD.ne']; rfl
      | 2 => rw [e2, mul_div_cancel₀ _ hD.ne']; rfl
    rw [hi]
    match i with
    | 0 => exact Real.sqrt_sq h0.le
    | 1 => exact Real.sqrt_sq h1.le
    | 2 => exact Real.sqrt_sq h2.le
  ext j
  match j with
  | 0 => exact (point_apply_castSucc _ 0).trans (hsh 0)
  | 1 => exact (point_apply_castSucc _ 1).trans (hsh 1)
  | 2 => exact (point_apply_castSucc _ 2).trans (hsh 2)
  | 3 => exact (point_apply_three _).trans hh

/-- Every point of the sphere whose first three coordinates are not negative is the image of
a point of the cube: the image is compact and contains the points with positive coordinates,
which come arbitrarily close. -/
theorem exists_point_eq {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1)
    (hpos : ∀ i : Fin 3, 0 ≤ y i.castSucc) : ∃ c ∈ cube, point c = y := by
  have hclosed : IsClosed (point '' cube) :=
    (isCompact_Icc.image_of_continuousOn continuousOn_point).isClosed
  let e : EuclideanSpace ℝ (Fin 4) := !₂[1, 1, 1, 0]
  have hcont : ContinuousAt (fun t : ℝ => (‖y + t • e‖)⁻¹ • (y + t • e)) 0 := by
    have h1 : Continuous fun t : ℝ => y + t • e := by fun_prop
    refine ContinuousAt.smul (ContinuousAt.inv₀ h1.norm.continuousAt ?_) h1.continuousAt
    simp [hy]
  have hlim : Tendsto (fun t : ℝ => (‖y + t • e‖)⁻¹ • (y + t • e)) (𝓝[>] 0) (𝓝 y) := by
    have h2 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [hy] using h2
  have hmem : y ∈ closure (point '' cube) := by
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht' : (0 : ℝ) < t := ht
    have hv : ∀ i : Fin 3, 0 < (y + t • e) i.castSucc := by
      intro i
      have hi := hpos i
      have he : e i.castSucc = 1 := by
        match i with
        | 0 => simp [e]
        | 1 => simp [e]
        | 2 => simp [e]
      rw [PiLp.add_apply, PiLp.smul_apply, he, smul_eq_mul, mul_one]
      linarith
    have hne : y + t • e ≠ 0 := by
      intro h
      have h0 := hv 0
      rw [h] at h0
      simp at h0
    have hn : 0 < ‖y + t • e‖ := norm_pos_iff.2 hne
    have hc : ∀ i : Fin 3, 0 < ((‖y + t • e‖)⁻¹ • (y + t • e)) i.castSucc := by
      intro i
      rw [PiLp.smul_apply, smul_eq_mul]
      exact mul_pos (inv_pos.2 hn) (hv i)
    obtain ⟨c, hc', hcy⟩ := exists_point_eq_of_pos (norm_smul_inv_norm hne) (hc 0) (hc 1) (hc 2)
    exact ⟨c, hc', hcy⟩
  rw [hclosed.closure_eq] at hmem
  exact hmem

end BorromeanOctant

open BorromeanOctant

/-- The octant of the 3-sphere on which the first three coordinates are not negative is
homeomorphic to the unit cube, in such a way that the coordinate `i` vanishes exactly on the
two faces `c (i + 2) = 0` and `c i = 1` of the cube, and that the points of the three curves
`borromeanCurve` in the octant are the points of the three skew edges of the cube. -/
theorem exists_homeomorph_cube_octant :
    ∃ Φ : ↥cube ≃ₜ ↥octant,
      (∀ (c : ↥cube) (i : Fin 3),
        ((Φ c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i.castSucc = 0
          ↔ ((c : Fin 3 → ℝ) (i + 2) = 0 ∨ (c : Fin 3 → ℝ) i = 1)) ∧
      ∀ c : ↥cube,
        (∃ i θ, ((Φ c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
          borromeanCurve i θ) ↔ (c : Fin 3 → ℝ) ∈ skewEdges := by
  have hmem : ∀ c : ↥cube, point c ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun c =>
    mem_sphere_zero_iff_norm.2 (norm_point c.2)
  have hoct : ∀ c : ↥cube, (⟨point c, hmem c⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      octant := fun c i => by
    change 0 ≤ point c i.castSucc
    rw [point_apply_castSucc]
    exact Real.sqrt_nonneg _
  let f : ↥cube → ↥octant := fun c => ⟨⟨point c, hmem c⟩, hoct c⟩
  have hf : Continuous f :=
    (continuousOn_point.domRestrict.subtype_mk _).subtype_mk _
  have hinj : Function.Injective f := fun c c' h =>
    Subtype.ext (point_injOn c.2 c'.2
      (congrArg (fun y : ↥octant => ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))) h))
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨c, hc, hcy⟩ := exists_point_eq (mem_sphere_zero_iff_norm.1 y.1.2) y.2
    exact ⟨⟨c, hc⟩, Subtype.ext (Subtype.ext hcy)⟩
  have : CompactSpace ↥cube := isCompact_iff_compactSpace.1 isCompact_Icc
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf,
    fun c i => point_apply_castSucc_eq_zero_iff c.2 i,
    fun c => exists_point_eq_borromeanCurve_iff c.2⟩

end Knot
