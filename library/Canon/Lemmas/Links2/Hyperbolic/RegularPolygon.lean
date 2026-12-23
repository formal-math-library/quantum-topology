/-
Regular polygons in the complex plane.
-/
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Regular polygons and their triangles

The regular polygon of the `n`-th roots of unity is divided into `n` triangles with a corner at the
origin. The triangle with the vertices `0`, `1` and `exp (2πi / n)` is the part of an angular region
where a linear function is at most one.

## Main results

* `Published2.Hyperbolic.RegularPolygon.exists_mem_triangle_iff`: the triangle.
* `Published2.Hyperbolic.RegularPolygon.exists_mem_polygon_iff`: the polygon is the union of the
  rotated copies of the triangle.
-/

open Hyperbolic Real

noncomputable section

namespace Published2.Hyperbolic.RegularPolygon

variable {n : ℕ}

/-- The signs of the sine and the cosine of `π / n`. -/
theorem sin_pos_of_three_le (hn : 3 ≤ n) : 0 < sin (π / n) ∧ 0 < cos (π / n) ∧ 0 < π / n := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < π / n := by positivity
  have h2 : π / n ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le three_pos h
  exact ⟨sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, h1⟩

/-- The vertex `exp (2πi / n)` of the regular polygon, next to the vertex `1`. -/
def root (n : ℕ) : ℂ :=
  Complex.exp (2 * π * Complex.I / n)

/-- The vertex as a square. -/
theorem root_eq (n : ℕ) : root n = Complex.exp ((π / n : ℝ) * Complex.I) ^ 2 := by
  rw [root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The difference of the squares of two points of the unit circle. -/
theorem exp_sq_sub_exp_sq (a b : ℝ) :
    Complex.exp (a * Complex.I) ^ 2 - Complex.exp (b * Complex.I) ^ 2 =
      sin (a - b) *
        (2 * Complex.I * Complex.exp (a * Complex.I) * Complex.exp (b * Complex.I)) := by
  have ha := Complex.exp_ne_zero (a * Complex.I)
  have hb := Complex.exp_ne_zero (b * Complex.I)
  have h1 : Complex.exp ((a - b) * Complex.I) =
      Complex.exp (a * Complex.I) / Complex.exp (b * Complex.I) := by
    rw [← Complex.exp_sub, sub_mul]
  have h2 : Complex.exp (-(a - b) * Complex.I) =
      Complex.exp (b * Complex.I) / Complex.exp (a * Complex.I) := by
    rw [← Complex.exp_sub, neg_sub, sub_mul]
  rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_sub, h1, h2]
  generalize Complex.exp (a * Complex.I) = x at *
  generalize Complex.exp (b * Complex.I) = y at *
  field_simp
  linear_combination (x ^ 2 - y ^ 2) * Complex.I_sq

/-- The sum of one and the square of a point of the unit circle. -/
theorem one_add_exp_sq (a : ℝ) :
    1 + Complex.exp (a * Complex.I) ^ 2 = cos a * (2 * Complex.exp (a * Complex.I)) := by
  have ha := Complex.exp_ne_zero (a * Complex.I)
  have h2 : Complex.exp (-a * Complex.I) = (Complex.exp (a * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg, neg_mul]
  rw [Complex.ofReal_cos, Complex.cos, h2]
  generalize Complex.exp (a * Complex.I) = x at *
  field_simp
  ring

/-- The vertex is on the unit circle. -/
theorem normSq_root (n : ℕ) : Complex.normSq (root n) = 1 := by
  rw [root_eq, map_pow, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, one_pow]

/-- The angular region between the rays through `1` and `exp (2πi / n)`. -/
def wedge (n : ℕ) : Set ℂ :=
  {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a + b * root n}

/-- The linear function with the value `1` at `1` and `exp (2πi / n)`. -/
def level (n : ℕ) (z : ℂ) : ℝ :=
  (z * Complex.exp (-(π / n : ℝ) * Complex.I)).re / cos (π / n)

/-- The function is additive. -/
theorem level_add (z w : ℂ) : level n (z + w) = level n z + level n w := by
  rw [level, add_mul, Complex.add_re, add_div, level, level]

/-- The function is homogeneous. -/
theorem level_mul (r : ℝ) (z : ℂ) : level n (r * z) = r * level n z := by
  rw [level, mul_assoc, Complex.re_ofReal_mul, mul_div_assoc, level]

/-- The value at `1`. -/
theorem level_one (hn : 3 ≤ n) : level n 1 = 1 := by
  have hc := (sin_pos_of_three_le hn).2.1.ne'
  rw [level, one_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, cos_neg, div_self hc]

/-- The value at `exp (2πi / n)`. -/
theorem level_root (hn : 3 ≤ n) : level n (root n) = 1 := by
  have hc := (sin_pos_of_three_le hn).2.1.ne'
  rw [level, root_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have : ((2 : ℕ) : ℂ) * ((π / n : ℝ) * Complex.I) + -(π / n : ℝ) * Complex.I =
      (π / n : ℝ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re, div_self hc]

/-- The value at a combination. -/
theorem level_wedge (hn : 3 ≤ n) (a b : ℝ) : level n (a + b * root n) = a + b := by
  have h := level_mul (n := n) a 1
  rw [mul_one] at h
  rw [level_add, level_mul, h, level_one hn, level_root hn, mul_one, mul_one]

/-- The triangle with the corners `0`, `r` and `r exp (2πi / n)`. -/
theorem exists_mem_triangle_iff (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) {z : ℂ} :
    (∃ w ∈ convexHull ℝ {0, 1, root n}, z = r * w) ↔ z ∈ wedge n ∧ level n z ≤ r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  constructor
  · rintro ⟨_, hw, rfl⟩
    obtain ⟨w, h0, h1, rfl⟩ := (mem_convexHull_triple_iff _ _ _ _).1 hw
    rw [Fin.sum_univ_three] at h1
    have h2 : (r * (w 0 • 0 + w 1 • 1 + w 2 • root n) : ℂ) =
        (r * w 1 : ℝ) + (r * w 2 : ℝ) * root n := by
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [h2, level_wedge hn]
    exact ⟨⟨_, _, mul_nonneg hr.le (h0 1), mul_nonneg hr.le (h0 2), rfl⟩, by nlinarith [h0 0]⟩
  · rintro ⟨⟨a, b, ha, hb, rfl⟩, h⟩
    rw [level_wedge hn] at h
    refine ⟨_, (mem_convexHull_triple_iff _ _ _ _).2
      ⟨![1 - (a + b) / r, a / r, b / r], ?_, ?_, rfl⟩, ?_⟩
    · intro i
      fin_cases i
      · exact sub_nonneg.2 ((div_le_one hr).2 h)
      · exact div_nonneg ha hr.le
      · exact div_nonneg hb hr.le
    · simp [Fin.sum_univ_three]
      ring
    · simp [mul_add]
      field_simp

/-- The segment from `r` to `r exp (2πi / n)`. -/
theorem exists_mem_side_iff (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) {z : ℂ} :
    (∃ w ∈ convexHull ℝ {1, root n}, z = r * w) ↔ z ∈ wedge n ∧ level n z = r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [convexHull_pair]
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    have h2 : (r * (a • 1 + b • root n) : ℂ) = (r * a : ℝ) + (r * b : ℝ) * root n := by
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [h2, level_wedge hn, ← mul_add, hab, mul_one]
    exact ⟨⟨_, _, mul_nonneg hr.le ha, mul_nonneg hr.le hb, rfl⟩, rfl⟩
  · rintro ⟨⟨a, b, ha, hb, rfl⟩, h⟩
    rw [level_wedge hn] at h
    refine ⟨_, ⟨a / r, b / r, div_nonneg ha hr.le, div_nonneg hb hr.le, ?_, rfl⟩, ?_⟩
    · rw [← add_div, h, div_self hr.ne']
    · simp [mul_add]
      field_simp

/-- A point of the unit circle as a combination of `1` and another point. -/
theorem sin_mul_exp (a b : ℝ) : (sin a : ℂ) * Complex.exp (b * Complex.I) =
    (sin (a - b) : ℝ) + (sin b : ℝ) * Complex.exp (a * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, sin_sub]
  push_cast
  ring

/-- Every point of the plane can be rotated into the angular region of the sector. -/
theorem exists_zpow_mul_mem_wedge (hn : 3 ≤ n) (z : ℂ) : ∃ k : ℤ, root n ^ k * z ∈ wedge n := by
  have h0 := (sin_pos_of_three_le hn).2.2
  have h3 : π / n ≤ π / 3 :=
    div_le_div_of_nonneg_left pi_pos.le three_pos (by exact_mod_cast hn)
  set a := 2 * (π / n) with ha
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hr : root n = Complex.exp (a * Complex.I) := by
    rw [root, ha]
    congr 1
    push_cast
    ring
  set x := z.arg / a with hx
  have h1 : 0 ≤ a * Int.fract x := mul_nonneg (by positivity) (Int.fract_nonneg x)
  have h2 : a * Int.fract x ≤ a := mul_le_of_le_one_right (by positivity) (Int.fract_lt_one x).le
  have h4 : a * Int.fract x = z.arg - a * ⌊x⌋ := by
    rw [Int.fract, mul_sub, hx, mul_div_cancel₀ _ (by positivity)]
  have h5 : root n ^ (-⌊x⌋) * z = ‖z‖ * Complex.exp ((a * Int.fract x : ℝ) * Complex.I) := by
    calc root n ^ (-⌊x⌋) * z = Complex.exp ((-⌊x⌋ : ℤ) * (a * Complex.I)) *
          (‖z‖ * Complex.exp (z.arg * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, hr, ← Complex.exp_int_mul]
      _ = _ := by
          rw [mul_left_comm, ← Complex.exp_add, h4]
          congr 2
          push_cast
          ring
  refine ⟨-⌊x⌋, ‖z‖ * (sin (a - a * Int.fract x) / sin a), ‖z‖ * (sin (a * Int.fract x) / sin a),
    ?_, ?_, ?_⟩
  · exact mul_nonneg (norm_nonneg z) (div_nonneg
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])) hs.le)
  · exact mul_nonneg (norm_nonneg z) (div_nonneg
      (sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos])) hs.le)
  · have h6 := sin_mul_exp a (a * Int.fract x)
    have h7 : (sin a : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [h5, hr]
    simp only [Complex.ofReal_mul ‖z‖, Complex.ofReal_div]
    generalize Complex.exp ((a * Int.fract x : ℝ) * Complex.I) = E at *
    generalize Complex.exp (a * Complex.I) = F at *
    generalize (sin a : ℂ) = s at *
    generalize (sin (a - a * Int.fract x) : ℂ) = s' at *
    generalize (sin (a * Int.fract x) : ℂ) = s'' at *
    field_simp
    linear_combination (‖z‖ : ℂ) * h6

/-- The vertices of the polygon are on one side of the line through two neighbouring ones. -/
theorem level_le_one (hn : 3 ≤ n) {v : ℂ} (hv : v ^ n = 1) : level n v ≤ 1 := by
  obtain ⟨hs, hc, h0⟩ := sin_pos_of_three_le hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, hj, rfl⟩ := (Complex.isPrimitiveRoot_exp n (by omega)).eq_pow_of_pow_eq_one hv
  have h1 : Complex.exp (2 * π * Complex.I / n) ^ j * Complex.exp (-(π / n : ℝ) * Complex.I) =
      Complex.exp ((2 * j * (π / n) - π / n : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [level, h1, Complex.exp_ofReal_mul_I_re, div_le_one hc]
  have h2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h3 : n * (π / n) = π := mul_div_cancel₀ _ (by positivity)
  rcases j.eq_zero_or_pos with rfl | h4
  · simp
  · have h5 : (1 : ℝ) ≤ j := by exact_mod_cast h4
    rcases le_total (2 * j * (π / n) - π / n) π with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi h0.le h (by nlinarith)
    · rw [← cos_two_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) (by nlinarith)

/-- The rotations by roots of unity preserve the polygon. -/
theorem mul_mem_polygon {u w : ℂ} (hu : u ^ n = 1) (hw : w ∈ convexHull ℝ {v : ℂ | v ^ n = 1}) :
    u * w ∈ convexHull ℝ {v : ℂ | v ^ n = 1} := by
  have h : u * w ∈ convexHull ℝ ((LinearMap.mulLeft ℝ u) '' {v : ℂ | v ^ n = 1}) :=
    (LinearMap.mulLeft ℝ u).image_convexHull _ ▸ ⟨w, hw, rfl⟩
  refine convexHull_mono ?_ h
  rintro _ ⟨v, hv, rfl⟩
  exact (mul_pow u v n).trans (by rw [hu, hv, one_mul])

/-- The vertex is a root of unity. -/
theorem root_pow (hn : 3 ≤ n) : root n ^ n = 1 :=
  (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one

/-- The centre of the polygon. -/
theorem zero_mem_polygon (hn : 3 ≤ n) : 0 ∈ convexHull ℝ {v : ℂ | v ^ n = 1} := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 := (convex_convexHull ℝ {v : ℂ | v ^ n = 1}).sum_mem (t := Finset.range n)
    (w := fun _ => (n : ℝ)⁻¹) (z := fun j => root n ^ j) (fun _ _ => by positivity)
    (by simp [h0]) fun j _ => subset_convexHull ℝ _
      (by rw [Set.mem_ofPred_eq, ← pow_mul, mul_comm, pow_mul, root_pow hn, one_pow])
  rwa [← Finset.smul_sum, root,
    (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero (by omega), smul_zero] at h1

/-- The regular polygon is the union of the rotated copies of a triangle. -/
theorem exists_mem_polygon_iff (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) {z : ℂ} :
    (∃ w ∈ convexHull ℝ {v : ℂ | v ^ n = 1}, z = r * w) ↔
      ∃ k : ℤ, root n ^ k * z ∈ wedge n ∧ level n (root n ^ k * z) ≤ r := by
  have hk : ∀ k : ℤ, (root n ^ k) ^ n = 1 := fun k => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, root_pow hn, one_zpow]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, h⟩ := exists_zpow_mul_mem_wedge hn (r * w)
    refine ⟨k, h, ?_⟩
    rw [mul_left_comm, level_mul]
    refine mul_le_of_le_one_right hr.le ?_
    refine convexHull_min (t := {v | level n v ≤ 1}) (fun v hv => level_le_one hn hv) ?_
      (mul_mem_polygon (hk k) hw)
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Complex.real_smul, Complex.real_smul, level_add, level_mul, level_mul]
    nlinarith
  · rintro ⟨k, h1, h2⟩
    obtain ⟨w, hw, h⟩ := (exists_mem_triangle_iff hn hr).2 ⟨h1, h2⟩
    have hw' : w ∈ convexHull ℝ {v : ℂ | v ^ n = 1} := by
      refine convexHull_min ?_ (convex_convexHull ℝ _) hw
      rintro _ (rfl | rfl | rfl)
      · exact zero_mem_polygon hn
      · exact subset_convexHull ℝ _ (one_pow n)
      · exact subset_convexHull ℝ _ (root_pow hn)
    refine ⟨root n ^ (-k) * w, mul_mem_polygon (hk (-k)) hw', ?_⟩
    have h0 : root n ≠ 0 := Complex.exp_ne_zero _
    rw [mul_left_comm, ← h, ← mul_assoc, ← zpow_add₀ h0, neg_add_cancel, zpow_zero, one_mul]

/-- The angular region of the sector, by inequalities. -/
theorem mem_wedge_iff (hn : 3 ≤ n) (z : ℂ) :
    z ∈ wedge n ↔ 0 ≤ z.im ∧ 0 ≤ z.re * sin (2 * (π / n)) - z.im * cos (2 * (π / n)) := by
  have h0 := (sin_pos_of_three_le hn).2.2
  have h3 : π / n ≤ π / 3 :=
    div_le_div_of_nonneg_left pi_pos.le three_pos (by exact_mod_cast hn)
  have hr : root n = Complex.exp ((2 * (π / n) : ℝ) * Complex.I) := by
    rw [root]
    congr 1
    push_cast
    ring
  set a := 2 * (π / n) with ha
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    rw [hr]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.add_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    exact ⟨by positivity, by nlinarith [mul_nonneg hx hs.le]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(z.re * sin a - z.im * cos a) / sin a, z.im / sin a, div_nonneg h2 hs.le,
      div_nonneg h1 hs.le, ?_⟩
    rw [hr]
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
      field_simp
      ring

end Published2.Hyperbolic.RegularPolygon
