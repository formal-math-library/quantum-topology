/-
The angle of a triangle of three circles with prescribed intersection angles.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Positivity
import Canon.Geometry.Hyperbolic.CirclePacking

/-!
# The corner of three circles with given intersection angles

Three circles of radii `x`, `y`, `z` meet pairwise at exterior angles whose cosines are `a` (for
the pair `y, z`), `b` (for `x, z`) and `c` (for `x, y`), all in `[0, 1]`. The triangle of their
centres is never degenerate, its angles sum to `π`, and the angle at the centre of the circle of
radius `x` increases with `y` and with `z` and decreases strictly with `x`.

Everything here is elementary algebra: with `P`, `Q`, `R` the three values of `cornerNum`, the
squares of the sides are `P + Q`, `P + R`, `Q + R`.

## Main results

* `CirclePattern.corner_add_corner_add_corner`: the angles sum to `π`.
* `CirclePattern.corner_mono`, `CirclePattern.corner_lt_of_lt_lt`: monotonicity.
* `CirclePattern.tendsto_corner_shrink`, `CirclePattern.tendsto_corner_grow`: the two limits.
* `CirclePattern.triangleAngle_zero_eq`: the link with `CirclePacking.triangleAngle`.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace CirclePattern

/-- The square of the distance of two centres: radii `x`, `y`, exterior angle of cosine `c`. -/
def sideSq (c x y : ℝ) : ℝ := x ^ 2 + y ^ 2 + 2 * c * x * y

/-- The product of the two sides at the centre of radius `x` with the cosine of their angle. -/
def cornerNum (a b c x y z : ℝ) : ℝ := x ^ 2 + c * x * y + b * x * z - a * y * z

/-- The cosine of the angle at the centre of radius `x`. -/
def cornerCos (a b c x y z : ℝ) : ℝ :=
  cornerNum a b c x y z / √(sideSq c x y * sideSq b x z)

/-- The angle at the centre of the circle of radius `x`. -/
def corner (a b c x y z : ℝ) : ℝ := arccos (cornerCos a b c x y z)

variable {a b c x y z : ℝ}

/-- Two neighbouring numerators add up to the square of the side between them. -/
theorem cornerNum_add_next (a b c x y z : ℝ) :
    cornerNum a b c x y z + cornerNum b c a y z x = sideSq c x y := by
  simp only [cornerNum, sideSq]; ring

/-- The other two neighbouring numerators add up to the square of their side. -/
theorem cornerNum_add_prev (a b c x y z : ℝ) :
    cornerNum a b c x y z + cornerNum c a b z x y = sideSq b x z := by
  simp only [cornerNum, sideSq]; ring

/-- A side between circles of positive radius has positive length. -/
theorem sideSq_pos (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 ≤ y) : 0 < sideSq c x y := by
  have : 0 ≤ c * x * y := by positivity
  have : 0 < x ^ 2 := by positivity
  simp only [sideSq]; nlinarith [sq_nonneg y]

/-- Four times the squared area of the triangle of centres is positive. -/
theorem sq_cornerNum_lt (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cornerNum a b c x y z ^ 2 < sideSq c x y * sideSq b x z := by
  have key : sideSq c x y * sideSq b x z - cornerNum a b c x y z ^ 2 =
      (1 - c ^ 2) * (x * y) ^ 2 + (1 - b ^ 2) * (x * z) ^ 2 + (1 - a ^ 2) * (y * z) ^ 2
      + 2 * (a + b * c) * (x * x * y * z) + 2 * (b + a * c) * (x * y * y * z)
      + 2 * (c + a * b) * (x * y * z * z) := by
    simp only [cornerNum, sideSq]; ring
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hc0, hc1⟩ := hc
  have h1 : 0 ≤ (1 - c ^ 2) * (x * y) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have h2 : 0 ≤ (1 - b ^ 2) * (x * z) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have h3 : 0 ≤ (1 - a ^ 2) * (y * z) ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  have h4 : 0 ≤ 2 * (b + a * c) * (x * y * y * z) := by positivity
  have h5 : 0 ≤ 2 * (c + a * b) * (x * y * z * z) := by positivity
  rcases ha0.eq_or_lt with h | h
  · subst h
    have : 0 < (y * z) ^ 2 := by positivity
    have : 0 ≤ 2 * (0 + b * c) * (x * x * y * z) := by positivity
    linarith
  · have : 0 < 2 * (a + b * c) * (x * x * y * z) := by positivity
    linarith

/-- The cosine of a corner lies strictly between `-1` and `1`: no triangle is degenerate. -/
theorem cornerCos_mem_Ioo (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cornerCos a b c x y z ∈ Ioo (-1 : ℝ) 1 := by
  have h := mul_pos (sideSq_pos hc.1 hx hy.le) (sideSq_pos hb.1 hx hz.le)
  have hs := Real.sqrt_pos.2 h
  have hn : |cornerNum a b c x y z| < √(sideSq c x y * sideSq b x z) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; exact sq_cornerNum_lt ha hb hc hx hy hz)
  rw [cornerCos, mem_Ioo, lt_div_iff₀ hs, div_lt_one hs]
  rw [abs_lt] at hn
  constructor <;> linarith [hn.1, hn.2]

/-- Corners lie strictly between `0` and `π`. -/
theorem corner_mem_Ioo (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    corner a b c x y z ∈ Ioo (0 : ℝ) π := by
  obtain ⟨h1, h2⟩ := cornerCos_mem_Ioo ha hb hc hx hy hz
  exact ⟨arccos_pos.2 h2, arccos_lt_pi.2 h1⟩

/-- The sine of a corner: twice the area over the product of the sides at it. -/
theorem sin_corner (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    sin (corner a b c x y z) =
      √(sideSq c x y * sideSq b x z - cornerNum a b c x y z ^ 2) /
        √(sideSq c x y * sideSq b x z) := by
  have h := mul_pos (sideSq_pos hc hx hy) (sideSq_pos hb hx hz)
  rw [corner, sin_arccos, cornerCos, div_pow, sq_sqrt h.le, one_sub_div h.ne',
    sqrt_div' _ h.le]

/-- The three corners of a triangle of centres sum to `π`. -/
theorem corner_add_corner_add_corner (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    corner a b c x y z + corner b c a y z x + corner c a b z x y = π := by
  set P := cornerNum a b c x y z with hP
  set Q := cornerNum b c a y z x with hQ
  set R := cornerNum c a b z x y with hR
  have hD : sideSq c x y = P + Q := (cornerNum_add_next a b c x y z).symm
  have hE : sideSq b x z = P + R := (cornerNum_add_prev a b c x y z).symm
  have hF : sideSq a y z = Q + R := (cornerNum_add_next b c a y z x).symm
  have hD' : sideSq c y x = P + Q := by rw [← hD]; simp only [sideSq]; ring
  have hE' : sideSq b z x = P + R := by rw [← hE]; simp only [sideSq]; ring
  have hF' : sideSq a z y = Q + R := by rw [← hF]; simp only [sideSq]; ring
  have hDpos : 0 < P + Q := hD ▸ sideSq_pos hc.1 hx hy.le
  have hEpos : 0 < P + R := hE ▸ sideSq_pos hb.1 hx hz.le
  have hFpos : 0 < Q + R := hF ▸ sideSq_pos ha.1 hy hz.le
  have hΔ : 0 < P * Q + P * R + Q * R := by
    have := sq_cornerNum_lt ha hb hc hx hy hz
    rw [← hP, hD, hE] at this
    nlinarith
  have sD := sq_sqrt hDpos.le
  have e1 : √((P + Q) * (P + R)) = √(P + Q) * √(P + R) := sqrt_mul hDpos.le _
  have e2 : √((Q + R) * (P + Q)) = √(Q + R) * √(P + Q) := sqrt_mul hFpos.le _
  have e3 : √((P + R) * (Q + R)) = √(P + R) * √(Q + R) := sqrt_mul hEpos.le _
  have c1 : cos (corner a b c x y z) = P / (√(P + Q) * √(P + R)) := by
    rw [corner, cos_arccos (cornerCos_mem_Ioo ha hb hc hx hy hz).1.le
      (cornerCos_mem_Ioo ha hb hc hx hy hz).2.le, cornerCos, ← hP, hD, hE, e1]
  have c2 : cos (corner b c a y z x) = Q / (√(Q + R) * √(P + Q)) := by
    rw [corner, cos_arccos (cornerCos_mem_Ioo hb hc ha hy hz hx).1.le
      (cornerCos_mem_Ioo hb hc ha hy hz hx).2.le, cornerCos, ← hQ, hF, hD', e2]
  have c3 : cornerCos c a b z x y = R / (√(P + R) * √(Q + R)) := by
    rw [cornerCos, ← hR, hE', hF', e3]
  have d1 : (P + Q) * (P + R) - P ^ 2 = P * Q + P * R + Q * R := by ring
  have d2 : (Q + R) * (P + Q) - Q ^ 2 = P * Q + P * R + Q * R := by ring
  have s1 : sin (corner a b c x y z) = √(P * Q + P * R + Q * R) / (√(P + Q) * √(P + R)) := by
    rw [sin_corner hb.1 hc.1 hx hy.le hz.le, ← hP, hD, hE, d1, e1]
  have s2 : sin (corner b c a y z x) = √(P * Q + P * R + Q * R) / (√(Q + R) * √(P + Q)) := by
    rw [sin_corner hc.1 ha.1 hy hz.le hx.le, ← hQ, hF, hD', d2, e2]
  have hsD := sqrt_pos.2 hDpos
  have hsE := sqrt_pos.2 hEpos
  have hsF := sqrt_pos.2 hFpos
  have sΔ := sq_sqrt hΔ.le
  have hSpos := sqrt_pos.2 hΔ
  generalize √(P * Q + P * R + Q * R) = S at s1 s2 sΔ hSpos
  have hcos : cos (corner a b c x y z + corner b c a y z x) =
      -(R / (√(P + R) * √(Q + R))) := by
    rw [cos_add, c1, c2, s1, s2]
    field_simp
    linear_combination R * sD - sΔ
  have hsin : 0 < sin (corner a b c x y z + corner b c a y z x) := by
    rw [sin_add, c1, c2, s1, s2, div_mul_div_comm, div_mul_div_comm, ← add_div,
      show S * Q + P * S = S * (P + Q) by ring]
    exact div_pos (mul_pos hSpos hDpos) (by positivity)
  obtain ⟨u1, u2⟩ := corner_mem_Ioo ha hb hc hx hy hz
  obtain ⟨v1, v2⟩ := corner_mem_Ioo hb hc ha hy hz hx
  have hle : corner a b c x y z + corner b c a y z x ≤ π := by
    by_contra hlt
    rw [not_le] at hlt
    have := sin_neg_of_neg_of_neg_pi_lt
      (x := corner a b c x y z + corner b c a y z x - 2 * π) (by linarith) (by linarith)
    rw [sin_sub_two_pi] at this
    linarith
  have h3 : corner c a b z x y = π - (corner a b c x y z + corner b c a y z x) := by
    rw [corner.eq_def c a b z x y, c3, ← neg_neg (R / (√(P + R) * √(Q + R))), ← hcos,
      arccos_neg, arccos_cos (by linarith) hle]
  linarith

/-- Exchanging the two neighbours does not change the corner. -/
theorem corner_swap (a b c x y z : ℝ) : corner a c b x z y = corner a b c x y z := by
  simp only [corner, cornerCos, cornerNum, mul_comm (sideSq b x z)]
  congr 2; ring

/-- A corner depends only on the ratios of the radii. -/
theorem corner_smul {s : ℝ} (hs : 0 < s) :
    corner a b c (s * x) (s * y) (s * z) = corner a b c x y z := by
  have h1 : cornerNum a b c (s * x) (s * y) (s * z) = s ^ 2 * cornerNum a b c x y z := by
    simp only [cornerNum]; ring
  have h2 : sideSq c (s * x) (s * y) * sideSq b (s * x) (s * z) =
      (s ^ 2) ^ 2 * (sideSq c x y * sideSq b x z) := by
    simp only [sideSq]; ring
  rw [corner, corner, cornerCos, cornerCos, h1, h2, sqrt_mul (sq_nonneg _),
    sqrt_sq (sq_nonneg _), mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

/-- The numerator of the derivative of the cosine of a corner in a neighbouring radius. -/
theorem deriv_numerator_eq (a b c x t z : ℝ) :
    (c * x - a * z) * sideSq c x t - cornerNum a b c x t z * (t + c * x) =
      -(x * ((1 - c ^ 2) * x * t + (a + b * c) * x * z + (b + a * c) * t * z)) := by
  simp only [cornerNum, sideSq]; ring

/-- The derivative of the cosine of a corner in a neighbouring radius. -/
theorem hasDerivAt_cornerCos (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t)
    (hz : 0 ≤ z) :
    HasDerivAt (fun t => cornerCos a b c x t z)
      (-(x * ((1 - c ^ 2) * x * t + (a + b * c) * x * z + (b + a * c) * t * z)) /
        (sideSq c x t * √(sideSq c x t * sideSq b x z))) t := by
  have hD := sideSq_pos hc hx ht
  have hE := sideSq_pos hb hx hz
  have hn : HasDerivAt (fun t => cornerNum a b c x t z) (c * x - a * z) t := by
    have := ((((hasDerivAt_id t).const_mul (c * x)).const_add (x ^ 2)).add_const (b * x * z)).sub
      (((hasDerivAt_id t).const_mul a).mul_const z)
    simpa [cornerNum] using! this
  have hd : HasDerivAt (fun t => sideSq c x t * sideSq b x z)
      ((2 * t + 2 * c * x) * sideSq b x z) t := by
    have : HasDerivAt (fun t => sideSq c x t) (2 * t + 2 * c * x) t := by
      have := ((hasDerivAt_pow 2 t).const_add (x ^ 2)).add
        ((hasDerivAt_id t).const_mul (2 * c * x))
      simpa [sideSq] using! this
    exact this.mul_const _
  have hq := hn.div (hd.sqrt (mul_pos hD hE).ne') (sqrt_pos.2 (mul_pos hD hE)).ne'
  refine hq.congr_deriv ?_
  rw [← deriv_numerator_eq a b c x t z]
  have hs := sq_sqrt (mul_pos hD hE).le
  have hs0 := sqrt_pos.2 (mul_pos hD hE)
  field_simp
  rw [hs]
  ring

/-- The cosine of a corner does not increase with a neighbouring radius. -/
theorem cornerCos_antitoneOn (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hz : 0 < z) :
    AntitoneOn (fun t => cornerCos a b c x t z) (Ioi 0) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => cornerCos a b c x t z) _ t :=
    fun t ht => hasDerivAt_cornerCos hb.1 hc.1 hx (le_of_lt (mem_Ioi.1 ht)) hz.le
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht : (0 : ℝ) < t := mem_Ioi.1 (interior_subset ht)
  have := ha.1
  have := hb.1
  have := hc.1
  have : (0 : ℝ) ≤ 1 - c ^ 2 := by nlinarith [hc.2]
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) ?_
  exact mul_nonneg (sideSq_pos hc.1 hx ht.le).le (sqrt_nonneg _)

/-- The cosine of a corner decreases strictly with a neighbouring radius, unless that pair of
circles is tangent and both meet the third at right angles. -/
theorem cornerCos_strictAntiOn (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hz : 0 < z) (h : c < 1 ∨ 0 < a + b) :
    StrictAntiOn (fun t => cornerCos a b c x t z) (Ioi 0) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => cornerCos a b c x t z) _ t :=
    fun t ht => hasDerivAt_cornerCos hb.1 hc.1 hx (le_of_lt (mem_Ioi.1 ht)) hz.le
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht : (0 : ℝ) < t := mem_Ioi.1 (interior_subset ht)
  obtain ⟨ha0, -⟩ := ha
  obtain ⟨hb0, -⟩ := hb
  obtain ⟨hc0, hc1⟩ := hc
  refine div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hx ?_))
    (mul_pos (sideSq_pos hc0 hx ht.le)
      (sqrt_pos.2 (mul_pos (sideSq_pos hc0 hx ht.le) (sideSq_pos hb0 hx hz.le))))
  rcases hc1.eq_or_lt with rfl | hlt
  · have h : 0 < a + b := h.resolve_left (lt_irrefl 1)
    have : 0 < (a + b) * (x * z + t * z) := by positivity
    nlinarith
  · have : 0 < 1 - c ^ 2 := by nlinarith
    positivity

/-- A corner does not decrease with a neighbouring radius. -/
theorem corner_mono_left (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {y' : ℝ} (h : y ≤ y') :
    corner a b c x y z ≤ corner a b c x y' z :=
  arccos_le_arccos (cornerCos_antitoneOn ha hb hc hx hz hy (mem_Ioi.2 (hy.trans_le h)) h)

/-- A corner does not decrease when both neighbouring radii grow. -/
theorem corner_mono (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {y' z' : ℝ}
    (h : y ≤ y') (h' : z ≤ z') : corner a b c x y z ≤ corner a b c x y' z' :=
  (corner_mono_left ha hb hc hx hy hz h).trans <| by
    rw [← corner_swap a b c x y' z, ← corner_swap a b c x y' z']
    exact corner_mono_left ha hc hb hx hz (hy.trans_le h) h'

/-- A corner increases strictly with a neighbouring radius outside the exceptional case. -/
theorem corner_lt_left (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hne : c < 1 ∨ 0 < a + b)
    {y' : ℝ} (h : y < y') : corner a b c x y z < corner a b c x y' z :=
  have hy' := hy.trans h
  arccos_lt_arccos (cornerCos_mem_Ioo ha hb hc hx hy' hz).1.le
    (cornerCos_strictAntiOn ha hb hc hx hz hne hy hy' h)
    (cornerCos_mem_Ioo ha hb hc hx hy hz).2.le

/-- A corner increases strictly when both neighbouring radii grow strictly. -/
theorem corner_lt_of_lt_lt (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {y' z' : ℝ}
    (h : y < y') (h' : z < z') : corner a b c x y z < corner a b c x y' z' := by
  by_cases hne : c < 1 ∨ 0 < a + b
  · exact (corner_lt_left ha hb hc hx hy hz hne h).trans_le
      (corner_mono ha hb hc hx (hy.trans h) hz le_rfl h'.le)
  · refine (corner_mono ha hb hc hx hy hz h.le le_rfl).trans_lt ?_
    rw [← corner_swap a b c x y' z, ← corner_swap a b c x y' z']
    refine corner_lt_left ha hc hb hx hz (hy.trans h) (Or.inl ?_) h'
    push Not at hne
    linarith [ha.1, hne.2]

/-- A corner increases strictly when one neighbouring radius grows, if the third pair of circles
is the exceptional one for neither of the two corners at the ends of the fixed side. -/
theorem corner_lt_or_next (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {z' : ℝ} (h : z < z') :
    corner a b c x y z < corner a b c x y z' ∨ corner b c a y z x < corner b c a y z' x := by
  by_cases hne : b < 1 ∨ 0 < a + c
  · left
    rw [← corner_swap a b c x y z, ← corner_swap a b c x y z']
    exact corner_lt_left ha hc hb hx hz hy hne h
  · right
    push Not at hne
    exact corner_lt_left hb hc ha hy hz hx (Or.inl (by linarith [hc.1, hne.2])) h

/-- The cosine of a corner through the ratios of `x` to its neighbours. -/
theorem cornerCos_eq_ratio (hy : 0 < y) (hz : 0 < z) :
    cornerCos a b c x y z =
      (x / y * (x / z) + c * (x / z) + b * (x / y) - a) /
        √(((x / y) ^ 2 + 1 + 2 * c * (x / y)) * ((x / z) ^ 2 + 1 + 2 * b * (x / z))) := by
  have h1 : cornerNum a b c x y z =
      y * z * (x / y * (x / z) + c * (x / z) + b * (x / y) - a) := by
    simp only [cornerNum]; field_simp
  have h2 : sideSq c x y * sideSq b x z = (y * z) ^ 2 *
      (((x / y) ^ 2 + 1 + 2 * c * (x / y)) * ((x / z) ^ 2 + 1 + 2 * b * (x / z))) := by
    simp only [sideSq]; field_simp
  rw [cornerCos, h1, h2, sqrt_mul (sq_nonneg _), sqrt_sq (mul_pos hy hz).le,
    mul_div_mul_left _ _ (mul_pos hy hz).ne']

/-- The cosine of a corner through the ratios of the neighbours to `x`. -/
theorem cornerCos_eq_inv_ratio (hx : 0 < x) :
    cornerCos a b c x y z = cornerCos a b c 1 (y / x) (z / x) := by
  have h1 : cornerNum a b c x y z = x ^ 2 * cornerNum a b c 1 (y / x) (z / x) := by
    simp only [cornerNum]; field_simp
  have h2 : sideSq c x y * sideSq b x z =
      (x ^ 2) ^ 2 * (sideSq c 1 (y / x) * sideSq b 1 (z / x)) := by
    simp only [sideSq]; field_simp
  rw [cornerCos, cornerCos, h1, h2, sqrt_mul (sq_nonneg _), sqrt_sq (sq_nonneg _),
    mul_div_mul_left _ _ (pow_ne_zero 2 hx.ne')]

/-- A circle that shrinks relative to both neighbours sees them under the supplement of their
intersection angle. -/
theorem tendsto_corner_shrink {ι : Type*} {l : Filter ι} {as bs cs x y z : ι → ℝ}
    (ha : Tendsto as l (𝓝 a)) (hb : Tendsto bs l (𝓝 b)) (hc : Tendsto cs l (𝓝 c))
    (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) (h : Tendsto (fun i => x i / y i) l (𝓝 0))
    (h' : Tendsto (fun i => x i / z i) l (𝓝 0)) :
    Tendsto (fun i => corner (as i) (bs i) (cs i) (x i) (y i) (z i)) l (𝓝 (π - arccos a)) := by
  have hnum := (((h.mul h').add (hc.mul h')).add (hb.mul h)).sub ha
  have hden := ((((h.pow 2).add_const 1).add ((hc.const_mul 2).mul h)).mul
    (((h'.pow 2).add_const 1).add ((hb.const_mul 2).mul h'))).sqrt
  have := (continuous_arccos.tendsto _).comp (hnum.div hden (by simp))
  simp only [mul_zero, add_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, mul_one, sqrt_one, div_one, arccos_neg] at this
  refine this.congr fun i => ?_
  simp only [Function.comp_apply, Pi.div_apply, corner, cornerCos_eq_ratio (hy i) (hz i)]

/-- A circle that grows relative to both neighbours sees them under a vanishing angle. -/
theorem tendsto_corner_grow {ι : Type*} {l : Filter ι} {as bs cs x y z : ι → ℝ}
    (ha : Tendsto as l (𝓝 a)) (hb : Tendsto bs l (𝓝 b)) (hc : Tendsto cs l (𝓝 c))
    (hx : ∀ i, 0 < x i) (h : Tendsto (fun i => y i / x i) l (𝓝 0))
    (h' : Tendsto (fun i => z i / x i) l (𝓝 0)) :
    Tendsto (fun i => corner (as i) (bs i) (cs i) (x i) (y i) (z i)) l (𝓝 0) := by
  have hnum := (((hc.mul h).const_add 1).add (hb.mul h')).sub ((ha.mul h).mul h')
  have hden := ((((h.pow 2).const_add 1).add ((hc.const_mul 2).mul h)).mul
    (((h'.pow 2).const_add 1).add ((hb.const_mul 2).mul h'))).sqrt
  have := (continuous_arccos.tendsto _).comp (hnum.div hden (by simp))
  simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_one, sqrt_one, div_one, arccos_one] at this
  refine this.congr fun i => ?_
  rw [corner, cornerCos_eq_inv_ratio (hx i)]
  simp only [Function.comp_apply, Pi.div_apply, cornerCos, cornerNum, sideSq, one_pow, mul_one]

/-- A corner depends continuously on positive radii and on the intersection angles. -/
theorem tendsto_corner {ι : Type*} {l : Filter ι} {as bs cs xs ys zs : ι → ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : Tendsto xs l (𝓝 x))
    (h2 : Tendsto ys l (𝓝 y)) (h3 : Tendsto zs l (𝓝 z)) (ha' : Tendsto as l (𝓝 a))
    (hb' : Tendsto bs l (𝓝 b)) (hc' : Tendsto cs l (𝓝 c)) :
    Tendsto (fun i => corner (as i) (bs i) (cs i) (xs i) (ys i) (zs i)) l
      (𝓝 (corner a b c x y z)) := by
  have hnum : Tendsto (fun i => cornerNum (as i) (bs i) (cs i) (xs i) (ys i) (zs i)) l
      (𝓝 (cornerNum a b c x y z)) :=
    ((((h1.pow 2).add ((hc'.mul h1).mul h2)).add ((hb'.mul h1).mul h3)).sub
      ((ha'.mul h2).mul h3))
  have hside : ∀ {ks us : ι → ℝ} {k u : ℝ}, Tendsto ks l (𝓝 k) → Tendsto us l (𝓝 u) →
      Tendsto (fun i => sideSq (ks i) (xs i) (us i)) l (𝓝 (sideSq k x u)) := fun hk hu =>
    ((h1.pow 2).add (hu.pow 2)).add (((hk.const_mul 2).mul h1).mul hu)
  exact (continuous_arccos.tendsto _).comp (hnum.div ((hside hc' h2).mul (hside hb' h3)).sqrt
    (sqrt_pos.2 (mul_pos (sideSq_pos hc hx hy) (sideSq_pos hb hx hz))).ne')

/-- The Euclidean angle of `CirclePacking.triangleAngle` is a corner. -/
theorem triangleAngle_zero_eq {θxy θxz θyz : ℝ} (hxy : 0 ≤ cos θxy) (hxz : 0 ≤ cos θxz)
    (hyz : 0 ≤ cos θyz) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    CirclePacking.triangleAngle 0 θxy θxz θyz x y z =
      corner (cos θyz) (cos θxz) (cos θxy) x y z := by
  have e : ∀ θ u v : ℝ, CirclePacking.centerDist 0 θ u v = √(sideSq (cos θ) u v) := fun θ u v => by
    show √_ = _
    congr 1; simp only [sideSq]; ring
  show arccos _ = _
  simp only [e, corner, cornerCos, sqrt_mul (sideSq_pos hxy hx hy.le).le,
    sq_sqrt (sideSq_pos hxy hx hy.le).le, sq_sqrt (sideSq_pos hxz hx hz.le).le,
    sq_sqrt (sideSq_pos hyz hy hz.le).le]
  congr 1
  rw [mul_assoc, ← mul_div_mul_left (cornerNum _ _ _ x y z) _ (two_ne_zero' ℝ)]
  congr 1
  simp only [cornerNum, sideSq]; ring

end CirclePattern
