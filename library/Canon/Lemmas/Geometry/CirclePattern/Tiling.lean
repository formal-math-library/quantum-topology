/-
Positively oriented triangles in the plane and crossing numbers.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Crossing numbers of triangles

For a point `z` off the lines involved, the signed crossings of the horizontal ray from `z` with
the three sides of a positively oriented triangle add up to `1` inside and to `0` outside. As
crossings are antisymmetric in the direction of a side, a closed surface of oriented triangles
covers every generic point with total multiplicity zero.

## Main results

* `CirclePattern.crossing_swap`, `CirclePattern.crossing_triangle`: the crossing numbers.
* `CirclePattern.exists_generic`: every non-empty open set has a point off finitely many lines.
* `CirclePattern.sq_le_normSq_of_one_le`: distance to the opposite side.
-/

open Set Complex

namespace CirclePattern

/-- The signed area of the parallelogram on `u` and `v`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The three areas at `z` add up to the area of the triangle. -/
theorem cross_add_cross_add_cross (a b c z : ℂ) :
    cross (b - a) (z - a) + cross (c - b) (z - b) + cross (a - c) (z - c) =
      cross (b - a) (c - a) := by
  simp only [cross, sub_re, sub_im]; ring

/-- The area at a side is the same from both of its ends, up to the orientation. -/
theorem cross_swap (a b z : ℂ) : cross (a - b) (z - b) = -cross (b - a) (z - a) := by
  simp only [cross, sub_re, sub_im]; ring

/-- The signed crossing of the ray `z + [0, ∞)` with the segment from `a` to `b`. -/
noncomputable def crossing (a b z : ℂ) : ℤ :=
  if a.im < z.im ∧ z.im < b.im ∧ 0 < cross (b - a) (z - a) then 1
  else if b.im < z.im ∧ z.im < a.im ∧ cross (b - a) (z - a) < 0 then -1 else 0

/-- Crossings are antisymmetric. -/
theorem crossing_swap (a b z : ℂ) : crossing b a z = -crossing a b z := by
  simp only [crossing, cross_swap a b z, neg_pos, neg_lt_zero]
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; grind)

/-- The areas at `z` weighted by the heights of the opposite corners cancel. -/
theorem cross_mul_height (a b c z : ℂ) :
    cross (b - a) (z - a) * (c.im - z.im) + cross (c - b) (z - b) * (a.im - z.im) +
      cross (a - c) (z - c) * (b.im - z.im) = 0 := by
  simp only [cross, sub_re, sub_im]; ring

/-- Crossing number of a triangle whose first corner is alone above the ray. -/
theorem crossing_triangle_of_above {a b c z : ℂ} (hpos : 0 < cross (b - a) (c - a))
    (hA : cross (b - a) (z - a) ≠ 0) (hB : cross (c - b) (z - b) ≠ 0)
    (hC : cross (a - c) (z - c) ≠ 0) (ha : z.im < a.im) (hb : b.im < z.im) (hc : c.im < z.im) :
    crossing a b z + crossing b c z + crossing c a z =
      if 0 < cross (b - a) (z - a) ∧ 0 < cross (c - b) (z - b) ∧ 0 < cross (a - c) (z - c)
      then 1 else 0 := by
  have hsum := cross_add_cross_add_cross a b c z
  have hh := cross_mul_height a b c z
  simp only [crossing, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, false_and, true_and,
    ↓reduceIte, add_zero]
  generalize cross (b - a) (z - a) = A at *
  generalize cross (c - b) (z - b) = B at *
  generalize cross (a - c) (z - c) = C at *
  rcases hA.lt_or_gt with hA | hA <;> rcases hC.lt_or_gt with hC | hC
  · exfalso
    have h1 := mul_pos_of_neg_of_neg hA (sub_neg.2 hc)
    have h2 := mul_pos_of_neg_of_neg hC (sub_neg.2 hb)
    have h3 : 0 < B * (a.im - z.im) := mul_pos (by linarith) (sub_pos.2 ha)
    linarith
  · simp [hA, hA.not_gt, hC]
  · simp [hA, hA.not_gt, hC.not_gt]
  · have hB' : 0 < B := (hB.lt_or_gt).resolve_left fun hB' => by
      have h1 := mul_neg_of_pos_of_neg hA (sub_neg.2 hc)
      have h2 := mul_neg_of_pos_of_neg hC (sub_neg.2 hb)
      have h3 := mul_neg_of_neg_of_pos hB' (sub_pos.2 ha)
      linarith
    simp [hA, hA.not_gt, hC, hB']

/-- Crossing number of a triangle whose first corner is alone below the ray. -/
theorem crossing_triangle_of_below {a b c z : ℂ} (hpos : 0 < cross (b - a) (c - a))
    (hA : cross (b - a) (z - a) ≠ 0) (hB : cross (c - b) (z - b) ≠ 0)
    (hC : cross (a - c) (z - c) ≠ 0) (ha : a.im < z.im) (hb : z.im < b.im) (hc : z.im < c.im) :
    crossing a b z + crossing b c z + crossing c a z =
      if 0 < cross (b - a) (z - a) ∧ 0 < cross (c - b) (z - b) ∧ 0 < cross (a - c) (z - c)
      then 1 else 0 := by
  have hsum := cross_add_cross_add_cross a b c z
  have hh := cross_mul_height a b c z
  simp only [crossing, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, false_and, true_and,
    ↓reduceIte, add_zero]
  generalize cross (b - a) (z - a) = A at *
  generalize cross (c - b) (z - b) = B at *
  generalize cross (a - c) (z - c) = C at *
  rcases hA.lt_or_gt with hA | hA <;> rcases hC.lt_or_gt with hC | hC
  · exfalso
    have h1 := mul_neg_of_neg_of_pos hA (sub_pos.2 hc)
    have h2 := mul_neg_of_neg_of_pos hC (sub_pos.2 hb)
    have h3 : B * (a.im - z.im) < 0 := mul_neg_of_pos_of_neg (by linarith) (sub_neg.2 ha)
    linarith
  · simp [hA.not_gt, hC.not_gt]
  · simp [hA, hC, hC.not_gt]
  · have hB' : 0 < B := (hB.lt_or_gt).resolve_left fun hB' => by
      have h1 := mul_pos hA (sub_pos.2 hc)
      have h2 := mul_pos hC (sub_pos.2 hb)
      have h3 := mul_pos_of_neg_of_neg hB' (sub_neg.2 ha)
      linarith
    simp [hA, hC.not_gt, hC, hB']

/-- The crossing number of a positively oriented triangle is the indicator of its inside. -/
theorem crossing_triangle {a b c z : ℂ} (hpos : 0 < cross (b - a) (c - a))
    (hA : cross (b - a) (z - a) ≠ 0) (hB : cross (c - b) (z - b) ≠ 0)
    (hC : cross (a - c) (z - c) ≠ 0) (ha : z.im ≠ a.im) (hb : z.im ≠ b.im) (hc : z.im ≠ c.im) :
    crossing a b z + crossing b c z + crossing c a z =
      if 0 < cross (b - a) (z - a) ∧ 0 < cross (c - b) (z - b) ∧ 0 < cross (a - c) (z - c)
      then 1 else 0 := by
  have hpos1 : 0 < cross (c - b) (a - b) := by
    simp only [cross, sub_re, sub_im] at hpos ⊢; linarith
  have hpos2 : 0 < cross (a - c) (b - c) := by
    simp only [cross, sub_re, sub_im] at hpos ⊢; linarith
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    rcases hc.lt_or_gt with hc | hc
  · simp only [crossing, ha.not_gt, hb.not_gt, hc.not_gt, false_and, ↓reduceIte, add_zero]
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    have := cross_mul_height a b c z
    nlinarith [mul_pos h1 (sub_pos.2 hc), mul_pos h2 (sub_pos.2 ha), mul_pos h3 (sub_pos.2 hb)]
  · rw [show crossing a b z + crossing b c z + crossing c a z =
      crossing c a z + crossing a b z + crossing b c z by ring]
    rw [crossing_triangle_of_below hpos2 hC hA hB hc ha hb]
    exact if_congr (by tauto) rfl rfl
  · rw [show crossing a b z + crossing b c z + crossing c a z =
      crossing b c z + crossing c a z + crossing a b z by ring]
    rw [crossing_triangle_of_below hpos1 hB hC hA hb hc ha]
    exact if_congr (by tauto) rfl rfl
  · exact crossing_triangle_of_above hpos hA hB hC ha hb hc
  · exact crossing_triangle_of_below hpos hA hB hC ha hb hc
  · rw [show crossing a b z + crossing b c z + crossing c a z =
      crossing b c z + crossing c a z + crossing a b z by ring]
    rw [crossing_triangle_of_above hpos1 hB hC hA hb hc ha]
    exact if_congr (by tauto) rfl rfl
  · rw [show crossing a b z + crossing b c z + crossing c a z =
      crossing c a z + crossing a b z + crossing b c z by ring]
    rw [crossing_triangle_of_above hpos2 hC hA hB hc ha hb]
    exact if_congr (by tauto) rfl rfl
  · simp only [crossing, ha.not_gt, hb.not_gt, hc.not_gt, false_and, and_false, ↓reduceIte,
      add_zero]
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    have := cross_mul_height a b c z
    nlinarith [mul_neg_of_pos_of_neg h1 (sub_neg.2 hc), mul_neg_of_pos_of_neg h2 (sub_neg.2 ha),
      mul_neg_of_pos_of_neg h3 (sub_neg.2 hb)]

/-- Every non-empty open set contains a point off finitely many given lines. -/
theorem exists_generic {ι : Type*} (s : Finset ι) {u a : ι → ℂ} (hu : ∀ i ∈ s, u i ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, ∀ i ∈ s, cross (u i) (z - a i) ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨hne.choose, hne.choose_spec, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨hj', hu'⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    have hcont : Continuous fun z => cross (u j) (z - a j) := by unfold cross; fun_prop
    have hne' : (U ∩ {z | cross (u j) (z - a j) ≠ 0}).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hne
      by_contra hempty
      have hzero : ∀ z ∈ U, cross (u j) (z - a j) = 0 := fun z hz =>
        by_contra fun h => hempty ⟨z, hz, h⟩
      have hc : Continuous fun t : ℝ => z₀ + t * (u j * I) := by fun_prop
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 (by simpa using hz₀)
      have hmem : z₀ + ((ε / 2 : ℝ) : ℂ) * (u j * I) ∈ U := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith
      have h1 := hzero _ hmem
      have h0 := hzero _ hz₀
      have hn : 0 < normSq (u j) := normSq_pos.2 hj'
      simp only [cross, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, normSq_apply] at h1 h0 hn
      nlinarith
    obtain ⟨z, ⟨hzU, hzj⟩, hzs⟩ :=
      ih hu' (hU.inter (isOpen_ne_fun hcont continuous_const)) hne'
    exact ⟨z, hzU, (Finset.forall_mem_insert _ _ _).2 ⟨hzj, hzs⟩⟩

/-- In a triangle of circle centres the open disc at a corner misses the opposite side: a point
beyond it is at least one radius away. -/
theorem sq_le_normSq_of_one_le {u v : ℂ} {x y z a b c : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : normSq u = x ^ 2 + y ^ 2 + 2 * c * x * y) (hv : normSq v = x ^ 2 + z ^ 2 + 2 * b * x * z)
    (huv : normSq (v - u) = y ^ 2 + z ^ 2 + 2 * a * y * z)
    {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hlm : 1 ≤ l + m) :
    x ^ 2 ≤ normSq (l * u + m * v) := by
  have key : normSq (l * u + m * v) =
      (l + m) * (l * normSq u + m * normSq v) - l * m * normSq (v - u) := by
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  rw [key, hu, hv, huv]
  have e : (l + m) * (l * (x ^ 2 + y ^ 2 + 2 * c * x * y) + m * (x ^ 2 + z ^ 2 + 2 * b * x * z)) -
      l * m * (y ^ 2 + z ^ 2 + 2 * a * y * z) = ((l + m) * x) ^ 2 + (l * y - m * z) ^ 2 +
        2 * (1 - a) * (l * m * y * z) + 2 * (l + m) * x * (l * c * y + m * b * z) := by ring
  rw [e]
  have h1 : 0 ≤ 2 * (1 - a) * (l * m * y * z) := mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ 2 * (l + m) * x * (l * c * y + m * b * z) := by positivity
  have h3 : x ^ 2 ≤ ((l + m) * x) ^ 2 := pow_le_pow_left₀ hx (le_mul_of_one_le_left hx hlm) 2
  linarith [sq_nonneg (l * y - m * z)]

end CirclePattern
