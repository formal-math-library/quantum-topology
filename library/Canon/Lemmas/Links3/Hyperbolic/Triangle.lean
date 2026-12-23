import Canon.Published3.Hyperbolic.Triangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The angles and the area of a hyperbolic triangle

The angles of a hyperbolic triangle with sides `x`, `y`, `z` have sines proportional to the square
root of the Gram determinant of the vertices, and the tangent of half the angle defect is that
square root divided by `1 + cosh x + cosh y + cosh z`.
-/

noncomputable section

namespace Published3.HyperbolicTriangle

open Real

/-- The Gram determinant in terms of the hyperbolic cosines of the sides. -/
theorem gramDet_eq (x y z : ℝ) : gramDet x y z =
    1 + 2 * cosh x * cosh y * cosh z - cosh x ^ 2 - cosh y ^ 2 - cosh z ^ 2 := by
  rw [gramDet, gramMatrix, Matrix.det_fin_three]
  simp
  ring

/-- The Gram determinant as a product that shows its sign. -/
theorem gramDet_eq_mul (x y z : ℝ) :
    gramDet x y z = (cosh z - cosh (x - y)) * (cosh (x + y) - cosh z) := by
  rw [gramDet_eq, cosh_sub, cosh_add]
  linear_combination sinh y ^ 2 * cosh_sq x + (cosh x ^ 2 - 1) * cosh_sq y

theorem gramDet_rotate (x y z : ℝ) : gramDet y z x = gramDet x y z := by
  rw [gramDet_eq, gramDet_eq]
  ring

/-- The Gram determinant is not negative for lengths that satisfy the triangle inequality. -/
theorem gramDet_nonneg {x y z : ℝ} (hz : |x - y| ≤ z) (hxyz : z ≤ x + y) :
    0 ≤ gramDet x y z := by
  rw [gramDet_eq_mul]
  have h0 : 0 ≤ z := (abs_nonneg _).trans hz
  refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 ?_)
  · exact cosh_le_cosh.2 (hz.trans (le_abs_self z))
  · exact cosh_le_cosh.2 (abs_le_abs hxyz (by linarith))

private theorem sq_div {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - ((cosh x * cosh y - cosh z) / (sinh x * sinh y)) ^ 2 =
      gramDet x y z / (sinh x * sinh y) ^ 2 := by
  have hx' := (sinh_pos_iff.2 hx).ne'
  have hy' := (sinh_pos_iff.2 hy).ne'
  rw [gramDet_eq]
  field_simp
  rw [sinh_sq, sinh_sq]
  ring

/-- The cosine of an angle, by the law of cosines. -/
theorem cos_angle {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 0 ≤ gramDet x y z) :
    cos (angle x y z) = (cosh x * cosh y - cosh z) / (sinh x * sinh y) := by
  have hsq : ((cosh x * cosh y - cosh z) / (sinh x * sinh y)) ^ 2 ≤ 1 := by
    have := sq_div (z := z) hx hy
    have h' : 0 ≤ gramDet x y z / (sinh x * sinh y) ^ 2 := div_nonneg h (sq_nonneg _)
    linarith
  have := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hsq)
  exact cos_arccos this.1 this.2

/-- The sine of an angle: the square root of the Gram determinant over the product of the
hyperbolic sines of the two sides. -/
theorem sin_angle {x y : ℝ} (z : ℝ) (hx : 0 < x) (hy : 0 < y) :
    sin (angle x y z) = √(gramDet x y z) / (sinh x * sinh y) := by
  rw [angle, sin_arccos, sq_div hx hy, sqrt_div' _ (sq_nonneg _),
    sqrt_sq (mul_pos (sinh_pos_iff.2 hx) (sinh_pos_iff.2 hy)).le]

theorem angle_nonneg (x y z : ℝ) : 0 ≤ angle x y z := arccos_nonneg _

theorem angle_le_pi (x y z : ℝ) : angle x y z ≤ π := arccos_le_pi _

private theorem cos_two_arctan (t : ℝ) : cos (2 * arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have : 1 + t ^ 2 ≠ 0 := by positivity
  rw [cos_two_mul, cos_sq_arctan]
  field_simp
  ring

private theorem sin_two_arctan (t : ℝ) : sin (2 * arctan t) = 2 * t / (1 + t ^ 2) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [sin_two_mul, sin_arctan, cos_arctan, mul_one_div, ← mul_div_assoc, div_div,
    mul_self_sqrt h.le]

private theorem add_eq_pi {u v : ℝ} (hu : 0 ≤ u) (hu' : u < 2 * π) (hv : 0 ≤ v) (hv' : v < π)
    (hcos : cos u = -cos v) (hsin : sin u = sin v) : u + v = π := by
  have hone : cos (u + v - π) = 1 := by
    rw [cos_sub_pi, cos_add, hcos, hsin]
    linear_combination cos_sq_add_sin_sq v
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hone
  have hpi := pi_pos
  have l1 : (n : ℝ) < 1 := by
    refine lt_of_mul_lt_mul_right ?_ (by linarith : 0 ≤ 2 * π)
    linarith
  have l2 : (-1 : ℝ) < n := by
    refine lt_of_mul_lt_mul_right ?_ (by linarith : 0 ≤ 2 * π)
    linarith
  have l1' : n < 1 := by exact_mod_cast l1
  have l2' : -1 < n := by exact_mod_cast l2
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, zero_mul] at hn
  linarith

/-- An angle is acute when the hyperbolic cosine of the opposite side is smaller than the product
of those of the other two. -/
theorem angle_lt_pi_div_two {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : cosh z < cosh x * cosh y) : angle x y z < π / 2 :=
  arccos_lt_pi_div_two.2
    (div_pos (sub_pos.2 h) (mul_pos (sinh_pos_iff.2 hx) (sinh_pos_iff.2 hy)))

private theorem angle_sum_lt {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    angle x y z + angle y z x + angle z x y < 2 * π := by
  have ha := one_lt_cosh.2 hx.ne'
  have hb := one_lt_cosh.2 hy.ne'
  have hc := one_lt_cosh.2 hz.ne'
  have key : ∀ {k l m : ℝ}, 1 < k → 1 < l → 1 < m → k * l ≤ m → k < l * m := fun hk hl hm h =>
    ((lt_mul_of_one_lt_right (by linarith) hl).trans_le h).trans
      (lt_mul_of_one_lt_left (by linarith) hl)
  have h1 := angle_le_pi x y z
  have h2 := angle_le_pi y z x
  have h3 := angle_le_pi z x y
  have hpi := pi_pos
  rcases lt_or_ge (cosh z) (cosh x * cosh y) with h | h
  · have := angle_lt_pi_div_two hx hy h
    rcases lt_or_ge (cosh x) (cosh y * cosh z) with h' | h'
    · have := angle_lt_pi_div_two hy hz h'
      linarith
    · have := angle_lt_pi_div_two hz hx (key hb hc ha h')
      linarith
  · have := angle_lt_pi_div_two hy hz (key ha hb hc h)
    have := angle_lt_pi_div_two hz hx (z := y) (by
      rw [mul_comm] at h ⊢
      exact key hb ha hc h)
    linarith

/-- The tangent of half the angle defect: the four angles add up to `π`. -/
theorem angle_add_angle_add_angle {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 0 ≤ gramDet x y z) :
    angle x y z + angle y z x + angle z x y +
      2 * arctan (√(gramDet x y z) / (1 + cosh x + cosh y + cosh z)) = π := by
  have hyzx : 0 ≤ gramDet y z x := by rwa [gramDet_rotate]
  have hzxy : 0 ≤ gramDet z x y := by rwa [← gramDet_rotate]
  have ha := one_lt_cosh.2 hx.ne'
  have hb := one_lt_cosh.2 hy.ne'
  have hc := one_lt_cosh.2 hz.ne'
  have sx := sinh_pos_iff.2 hx
  have sy := sinh_pos_iff.2 hy
  have sz := sinh_pos_iff.2 hz
  have c1 := cos_angle hx hy h
  have c2 := cos_angle hy hz hyzx
  have c3 := cos_angle hz hx hzxy
  have s1 := sin_angle z hx hy
  have s2 := sin_angle x hy hz
  have s3 := sin_angle y hz hx
  rw [gramDet_rotate] at s2
  rw [← gramDet_rotate] at s3
  set g := √(gramDet x y z) with hg
  have hg2 : g ^ 2 = 1 + 2 * cosh x * cosh y * cosh z - cosh x ^ 2 - cosh y ^ 2 - cosh z ^ 2 := by
    rw [hg, sq_sqrt h, gramDet_eq]
  have hg0 : 0 ≤ g := sqrt_nonneg _
  have hx2 := sinh_sq x
  have hy2 := sinh_sq y
  have hz2 := sinh_sq z
  generalize cosh x = a at *
  generalize cosh y = b at *
  generalize cosh z = c at *
  generalize sinh x = p at *
  generalize sinh y = q at *
  generalize sinh z = r at *
  have hD : 0 < 1 + a + b + c := by linarith
  have hDg : (1 + a + b + c) ^ 2 + g ^ 2 = 2 * (1 + a) * (1 + b) * (1 + c) := by
    rw [hg2]; ring
  have hpqr : (p * q * r) ^ 2 = (a ^ 2 - 1) * (b ^ 2 - 1) * (c ^ 2 - 1) := by
    rw [mul_pow, mul_pow, hx2, hy2, hz2]
  have hP : (p * q * r) ^ 2 ≠ 0 := by positivity
  have hcos : cos (angle x y z + angle y z x + angle z x y) =
      -cos (2 * arctan (g / (1 + a + b + c))) := by
    have e1 : cos (angle x y z + angle y z x + angle z x y) =
        ((a * b - c) * (b * c - a) * (c * a - b) -
          g ^ 2 * ((a * b - c) + (b * c - a) + (c * a - b))) / (p * q * r) ^ 2 := by
      rw [cos_add, cos_add, sin_add, c1, c2, c3, s1, s2, s3]
      field_simp
      ring
    have e2 : cos (2 * arctan (g / (1 + a + b + c))) =
        ((1 + a + b + c) ^ 2 - g ^ 2) / (2 * (1 + a) * (1 + b) * (1 + c)) := by
      rw [cos_two_arctan, ← hDg]
      field_simp
    rw [e1, e2, ← neg_div, div_eq_div_iff hP (by positivity), hpqr, hg2]
    ring
  have hsin : sin (angle x y z + angle y z x + angle z x y) =
      sin (2 * arctan (g / (1 + a + b + c))) := by
    have e1 : sin (angle x y z + angle y z x + angle z x y) =
        g * ((a * b - c) * (b * c - a) + (b * c - a) * (c * a - b) + (c * a - b) * (a * b - c) -
          g ^ 2) / (p * q * r) ^ 2 := by
      rw [sin_add, cos_add, sin_add, c1, c2, c3, s1, s2, s3]
      field_simp
      ring
    have e2 : sin (2 * arctan (g / (1 + a + b + c))) =
        g * (2 * (1 + a + b + c)) / (2 * (1 + a) * (1 + b) * (1 + c)) := by
      rw [sin_two_arctan, ← hDg]
      field_simp
    rw [e1, e2, div_eq_div_iff hP (by positivity), hpqr, hg2]
    ring
  exact add_eq_pi (add_nonneg (add_nonneg (angle_nonneg _ _ _) (angle_nonneg _ _ _))
    (angle_nonneg _ _ _)) (angle_sum_lt hx hy hz)
    (mul_nonneg zero_le_two (arctan_nonneg.2 (by positivity)))
    (by linarith [arctan_lt_pi_div_two (g / (1 + a + b + c))]) hcos hsin

/-- There is no angle at a vertex where a side of length `0` ends; the value is `π / 2`. -/
theorem angle_zero_left (y z : ℝ) : angle 0 y z = π / 2 := by
  rw [angle, sinh_zero, zero_mul, div_zero, arccos_zero]

/-- There is no angle at a vertex where a side of length `0` ends; the value is `π / 2`. -/
theorem angle_zero_right (x z : ℝ) : angle x 0 z = π / 2 := by
  rw [angle, sinh_zero, mul_zero, div_zero, arccos_zero]

/-- The tangent of half the area of a hyperbolic triangle, which may be degenerate. -/
theorem area_eq {x y z : ℝ} (hz : |x - y| ≤ z) (hxyz : z ≤ x + y) :
    area x y z = 2 * arctan (√(gramDet x y z) / (1 + cosh x + cosh y + cosh z)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := (abs_nonneg _).trans hz
  have hdeg : gramDet x y z = 0 → π ≤ angle x y z + angle y z x + angle z x y →
      area x y z = 2 * arctan (√(gramDet x y z) / (1 + cosh x + cosh y + cosh z)) := by
    intro h0 h
    rw [area, max_eq_left (by linarith), h0, sqrt_zero, zero_div, arctan_zero, mul_zero]
  rcases hx0.eq_or_lt with rfl | hx
  · have : z = y := by linarith
    subst this
    refine hdeg (by rw [gramDet_eq_mul]; simp) ?_
    rw [angle_zero_left, angle_zero_right]
    linarith [angle_nonneg z z 0]
  rcases hy0.eq_or_lt with rfl | hy
  · have : z = x := by linarith
    subst this
    refine hdeg (by rw [gramDet_eq_mul]; simp) ?_
    rw [angle_zero_left, angle_zero_right]
    linarith [angle_nonneg z z 0]
  rcases hz0.eq_or_lt with rfl | hz'
  · have : x = y := by linarith
    subst this
    refine hdeg (by rw [gramDet_eq_mul]; simp) ?_
    rw [angle_zero_left, angle_zero_right]
    linarith [angle_nonneg x x 0]
  have h := angle_add_angle_add_angle hx hy hz' (gramDet_nonneg hz hxyz)
  have h' : 0 ≤ arctan (√(gramDet x y z) / (1 + cosh x + cosh y + cosh z)) :=
    arctan_nonneg.2 (div_nonneg (sqrt_nonneg _)
      (by linarith [cosh_pos x, cosh_pos y, cosh_pos z]))
  rw [area, max_eq_right (by linarith)]
  linarith

end Published3.HyperbolicTriangle

end
