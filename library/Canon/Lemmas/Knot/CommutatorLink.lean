/-
A link of three unknotted circles whose third component represents the commutator of the
meridians of the first two.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Knot.Stereographic

/-!
# An explicit link of Borromean type

In the unit sphere of `ℝ⁴`, with coordinates `(x₀, x₁, x₂, x₃)`, the component `0` is the great
circle `x₂ = x₃ = 0` and the component `1` the circle `x₂ = -3/5, x₃ = 0`; they bound the disjoint
discs `x₃ = 0, x₂ ≥ 0` and `x₃ = 0, x₂ ≤ -3/5`.  The component `2` turns once about the axis and
crosses the sphere `x₃ = 0` six times: through the first disc, the second, the gap between them,
and again in this order with the opposite directions.

## Main definitions and results

* `Knot.CommutatorLink.link`: the link.
* `Knot.CommutatorLink.offCircles`: the points off the first two components.
* `Knot.CommutatorLink.height_crossing`: where the third component crosses `x₃ = 0`.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace Knot.CommutatorLink

/-- The third coordinate of the points of each component. -/
def height : Fin 3 → ℝ → ℝ :=
  ![fun _ => 0, fun _ => -3 / 5, fun t => -3 / 10 + cos (2 * t + π / 6) / 2]

/-- The fourth coordinate of the points of each component. -/
def depth : Fin 3 → ℝ → ℝ := ![fun _ => 0, fun _ => 0, fun t => sin (3 * t) / 10]

/-- The distance from the plane of the last two coordinates. -/
def planeRadius (i : Fin 3) (t : ℝ) : ℝ := √(1 - height i t ^ 2 - depth i t ^ 2)

/-- The components as curves in `ℝ⁴`. -/
def curve (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[planeRadius i t * cos t, planeRadius i t * sin t, height i t, depth i t]

/-- Each component stays away from the circle `x₀ = x₁ = 0`. -/
theorem height_sq_add_depth_sq_lt (i : Fin 3) (t : ℝ) : height i t ^ 2 + depth i t ^ 2 < 1 := by
  fin_cases i
  · simp [height, depth]
  · simp [height, depth]; norm_num
  · simp [height, depth]
    nlinarith [abs_le.1 (abs_cos_le_one (2 * t + π / 6)), abs_le.1 (abs_sin_le_one (3 * t))]

/-- The distance from the plane of the last two coordinates is positive. -/
theorem planeRadius_pos (i : Fin 3) (t : ℝ) : 0 < planeRadius i t :=
  sqrt_pos.2 (by linarith [height_sq_add_depth_sq_lt i t])

/-- The coordinates are smooth. -/
theorem contDiff_height_depth (i : Fin 3) :
    ContDiff ℝ ∞ (height i) ∧ ContDiff ℝ ∞ (depth i) := by
  fin_cases i
  · exact ⟨contDiff_const, contDiff_const⟩
  · exact ⟨contDiff_const, contDiff_const⟩
  · exact ⟨contDiff_const.add ((contDiff_cos.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)).div_const 2),
      (contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 10⟩

/-- The distance from the plane of the last two coordinates is smooth. -/
theorem contDiff_planeRadius (i : Fin 3) : ContDiff ℝ ∞ (planeRadius i) :=
  ((contDiff_const.sub ((contDiff_height_depth i).1.pow 2)).sub
    ((contDiff_height_depth i).2.pow 2)).sqrt fun t =>
      ne_of_gt (show (0 : ℝ) < 1 - height i t ^ 2 - depth i t ^ 2 by
        linarith [height_sq_add_depth_sq_lt i t])

/-- The components are smooth curves. -/
theorem contDiff_curve (i : Fin 3) : ContDiff ℝ ∞ (curve i) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (contDiff_planeRadius i).mul contDiff_cos
  · exact (contDiff_planeRadius i).mul contDiff_sin
  · exact (contDiff_height_depth i).1
  · exact (contDiff_height_depth i).2

/-- The components lie on the unit sphere. -/
theorem curve_mem_sphere (i : Fin 3) (t : ℝ) :
    curve i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖curve i t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_four]
    have h1 : planeRadius i t ^ 2 = 1 - height i t ^ 2 - depth i t ^ 2 :=
      sq_sqrt (by linarith [height_sq_add_depth_sq_lt i t])
    show (planeRadius i t * cos t) ^ 2 + (planeRadius i t * sin t) ^ 2 + height i t ^ 2 +
      depth i t ^ 2 = 1
    linear_combination h1 + planeRadius i t ^ 2 * sin_sq_add_cos_sq t
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (curve i t)]

/-- The components have period `2π`. -/
theorem periodic_curve (i : Fin 3) : Function.Periodic (curve i) (2 * π) := by
  intro t
  have hh : height i (t + 2 * π) = height i t := by
    fin_cases i
    · rfl
    · rfl
    · show _ + cos (2 * (t + 2 * π) + π / 6) / 2 = _
      rw [show 2 * (t + 2 * π) + π / 6 = 2 * t + π / 6 + (2 : ℤ) * (2 * π) by push_cast; ring,
        cos_add_int_mul_two_pi]
      rfl
  have hd : depth i (t + 2 * π) = depth i t := by
    fin_cases i
    · rfl
    · rfl
    · show sin (3 * (t + 2 * π)) / 10 = _
      rw [show 3 * (t + 2 * π) = 3 * t + (3 : ℤ) * (2 * π) by push_cast; ring,
        sin_add_int_mul_two_pi]
      rfl
  simp only [curve, planeRadius, hh, hd, cos_add_two_pi, sin_add_two_pi]

/-- The components have no stationary point. -/
theorem deriv_curve_ne_zero (i : Fin 3) (t : ℝ) : deriv (curve i) t ≠ 0 := by
  intro h0
  have hd : HasDerivAt (curve i) 0 t := by
    have h1 := ((contDiff_curve i).differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
    rwa [h0] at h1
  rw [hasDerivAt_euclidean_iff] at hd
  have hr := ((contDiff_planeRadius i).differentiable (by simp)).differentiableAt.hasDerivAt
    (x := t)
  have e1 := (hr.mul (hasDerivAt_cos t)).unique (hd 0)
  have e2 := (hr.mul (hasDerivAt_sin t)).unique (hd 1)
  simp only [PiLp.zero_apply] at e1 e2
  refine (planeRadius_pos i t).ne' ?_
  linear_combination cos t * e2 - sin t * e1 - planeRadius i t * sin_sq_add_cos_sq t

/-- Where the third component crosses `x₃ = 0` its third coordinate is one of three values. -/
theorem height_crossing (k : ℤ) :
    height 2 (k * π / 3) = ![-3 / 10 + √3 / 4, -3 / 10 - √3 / 4, -3 / 10]
      (⟨(k % 3).toNat, by omega⟩ : Fin 3) := by
  obtain ⟨q, r, hk, hr⟩ : ∃ (q : ℤ) (r : Fin 3), k = 3 * q + r ∧ (r : ℕ) = (k % 3).toNat :=
    ⟨k / 3, ⟨(k % 3).toNat, by omega⟩, by simp; omega, rfl⟩
  rw [show (⟨(k % 3).toNat, _⟩ : Fin 3) = r from Fin.ext hr.symm]
  have e : 2 * ((k : ℝ) * π / 3) + π / 6 = (2 * r * π / 3 + π / 6) + (q : ℤ) * (2 * π) := by
    rw [hk]; push_cast; ring
  show _ + cos (2 * ((k : ℝ) * π / 3) + π / 6) / 2 = _
  rw [e, cos_add_int_mul_two_pi]
  fin_cases r
  · simp [cos_pi_div_six]; ring
  · simp only [Nat.cast_one, mul_one]
    rw [show 2 * π / 3 + π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
    simp; ring
  · simp only [Nat.cast_ofNat]
    rw [show 2 * 2 * π / 3 + π / 6 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]
    simp

/-- The bounds on the square root of three used for the crossings. -/
theorem sqrt_three_bounds : (17 / 10 : ℝ) < √3 ∧ √3 < 9 / 5 :=
  ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The third component meets neither of the first two. -/
theorem height_two_ne (t : ℝ) (h : depth 2 t = 0) :
    height 2 t ≠ 0 ∧ height 2 t ≠ -3 / 5 := by
  have hs : sin (3 * t) = 0 := by
    have h' : sin (3 * t) / 10 = 0 := h
    linarith
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
  obtain rfl : t = k * π / 3 := by linarith
  rw [height_crossing]
  obtain ⟨b1, b2⟩ := sqrt_three_bounds
  generalize (⟨(k % 3).toNat, _⟩ : Fin 3) = r
  fin_cases r <;> refine ⟨fun he => ?_, fun he => ?_⟩ <;> simp at he <;> linarith

/-- The components are disjoint and injective modulo their period. -/
theorem curve_injective (i j : Fin 3) (s t : ℝ) (h : curve i s = curve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨e0, e1, e2, e3⟩ := euclidean_four_ext_iff.1 h
  have e2' : height i s = height j t := e2
  have e3' : depth i s = depth j t := e3
  have hr : planeRadius i s = planeRadius j t := by rw [planeRadius, e2', e3', planeRadius]
  have e0' : planeRadius i s * cos s = planeRadius j t * cos t := e0
  have e1' : planeRadius i s * sin s = planeRadius j t * sin t := e1
  rw [hr] at e0' e1'
  refine ⟨?_, exists_int_sub_eq_of_cos_eq_of_sin_eq
    (mul_left_cancel₀ (planeRadius_pos j t).ne' e0')
    (mul_left_cancel₀ (planeRadius_pos j t).ne' e1')⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd e2'.symm (height_two_ne t e3'.symm).1
    | exact absurd e2'.symm (height_two_ne t e3'.symm).2
    | exact absurd e2' (height_two_ne s e3').1
    | exact absurd e2' (height_two_ne s e3').2
    | exact absurd e2' (by norm_num [height])

/-- The link of the three curves. -/
def link : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  Link.ofSphereCurve curve contDiff_curve curve_mem_sphere periodic_curve deriv_curve_ne_zero
    curve_injective

/-- The coordinates of a point of the link. -/
theorem coe_link (i : Fin 3) (t : ℝ) :
    (link i t : EuclideanSpace ℝ (Fin 4)) = curve i t := rfl

/-- The points off the first two components. -/
def offCircles : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 3 ≠ 0 ∨ (x.1 2 ≠ 0 ∧ x.1 2 ≠ -3 / 5)}

/-- A point with third coordinate `height i 0` and `x₃ = 0` is on the component `i`, for
`i = 0, 1`. -/
theorem mem_range_link {i : Fin 3} (hi : i = 0 ∨ i = 1)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h3 : x.1 3 = 0) (h2 : x.1 2 = height i 0) : x ∈ Set.range (link i) := by
  have hconst : ∀ t, height i t = height i 0 ∧ depth i t = 0 := by
    rcases hi with rfl | rfl <;> exact fun t => ⟨rfl, rfl⟩
  set z : ℂ := ⟨x.1 0, x.1 1⟩ with hz
  have hsum := norm_sq_eq_sum_four x.1
  rw [mem_sphere_zero_iff_norm.1 x.2, h3, h2] at hsum
  have hn : ‖z‖ = planeRadius i z.arg := by
    rw [planeRadius, (hconst _).1, (hconst _).2, Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith
  have hz0 : z ≠ 0 := fun h => (planeRadius_pos i z.arg).ne' (by rw [← hn, h, norm_zero])
  refine ⟨z.arg, Subtype.ext ?_⟩
  rw [coe_link, euclidean_four_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show planeRadius i z.arg * cos z.arg = x.1 0
    rw [← hn, Complex.norm_mul_cos_arg]
  · show planeRadius i z.arg * sin z.arg = x.1 1
    rw [← hn, Complex.norm_mul_sin_arg]
  · exact (hconst _).1.trans h2.symm
  · exact (hconst _).2.trans h3.symm

/-- The complement of the link lies off the first two components. -/
theorem compl_subset_offCircles : (⋃ i, Set.range (link i))ᶜ ⊆ offCircles := by
  intro x hx
  by_contra h
  simp only [offCircles, Set.mem_ofPred_eq, not_or, not_and_or, not_not] at h
  rcases h.2 with h2 | h2
  · exact hx (Set.mem_iUnion.2 ⟨0, mem_range_link (Or.inl rfl) h.1 h2⟩)
  · exact hx (Set.mem_iUnion.2 ⟨1, mem_range_link (Or.inr rfl) h.1 h2⟩)

/-- The third component lies off the first two. -/
theorem link_two_mem_offCircles (t : ℝ) : link 2 t ∈ offCircles := by
  show depth 2 t ≠ 0 ∨ (height 2 t ≠ 0 ∧ height 2 t ≠ -3 / 5)
  by_cases h : depth 2 t = 0
  · exact Or.inr (height_two_ne t h)
  · exact Or.inl h

end Knot.CommutatorLink
