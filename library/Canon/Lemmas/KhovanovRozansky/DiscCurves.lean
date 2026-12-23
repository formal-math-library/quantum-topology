import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curves in the unit disc

Explicit curves in the closed unit disc of the complex plane, with the facts about their
position and their intersections that are needed to see them as the edges and loops of graphs
embedded in the disc: a diameter, a round circle, a short segment on the imaginary axis with four
segments joining its ends to the unit circle, and two parabolic arcs joining its ends to each
other.
-/

namespace KhovanovRozansky.DiscCurves

open Set

noncomputable section

/-- A complex number lies in the open unit disc when the sum of the squares of its real and
imaginary parts is less than `1`. -/
theorem mem_ball_iff {z : ℂ} : z ∈ Metric.ball (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

/-- A complex number lies on the unit circle when the sum of the squares of its real and
imaginary parts is `1`. -/
theorem mem_sphere_iff {z : ℂ} : z ∈ Metric.sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [sq]

/-- The curve `t ↦ x(t) + i y(t)` on `[0, 1]`. -/
def curve (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) : C(unitInterval, ℂ) :=
  ⟨fun t => (x t : ℂ) + (y t : ℂ) * Complex.I, by fun_prop⟩

/-- The real part of a point of `curve x y`. -/
@[simp]
theorem curve_re (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) (t : unitInterval) :
    (curve x y hx hy t).re = x t := by
  simp [curve]

/-- The imaginary part of a point of `curve x y`. -/
@[simp]
theorem curve_im (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) (t : unitInterval) :
    (curve x y hx hy t).im = y t := by
  simp [curve]

/-! ### The round circle of radius one half -/

/-- The circle of radius `1 / 2` around the origin, run through counterclockwise. -/
def halfCircle : C(Circle, ℂ) := ⟨fun z => (z : ℂ) / 2, by fun_prop⟩

/-- The circle of radius `1 / 2` lies in the open unit disc. -/
theorem halfCircle_mem_ball (z : Circle) : halfCircle z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  simp only [halfCircle, ContinuousMap.coe_mk, norm_div, Circle.norm_coe]
  norm_num

/-- The circle of radius `1 / 2` is run through once. -/
theorem halfCircle_injective : Function.Injective halfCircle := by
  intro z z' h
  simp only [halfCircle, ContinuousMap.coe_mk] at h
  exact Circle.ext (by simpa using h)

/-- The points of the circle of radius `1 / 2` have norm `1 / 2`. -/
theorem norm_halfCircle (z : Circle) : ‖halfCircle z‖ = 1 / 2 := by
  simp only [halfCircle, ContinuousMap.coe_mk, norm_div, Circle.norm_coe]
  norm_num

/-- The circle of radius `1 / 2` consists of the complex numbers of norm `1 / 2`. -/
theorem mem_range_halfCircle {z : ℂ} : z ∈ range halfCircle ↔ ‖z‖ = 1 / 2 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact norm_halfCircle w
  · intro h
    refine ⟨⟨2 * z, mem_sphere_zero_iff_norm.2 (by rw [norm_mul, h]; norm_num)⟩, ?_⟩
    change (2 * z) / 2 = z
    ring

/-! ### The diameter -/

/-- The diameter of the unit disc from `-1` to `1`. -/
def diameter : C(unitInterval, ℂ) :=
  curve (fun t => 2 * t - 1) (fun _ => 0) (by fun_prop) (by fun_prop)

/-- The diameter starts at `-1`. -/
theorem diameter_zero : diameter 0 = -1 := by
  apply Complex.ext <;> simp [diameter]

/-- The diameter ends at `1`. -/
theorem diameter_one : diameter 1 = 1 := by
  apply Complex.ext <;> simp [diameter]; norm_num

/-- The diameter lies in the open unit disc, except for its two ends. -/
theorem diameter_mem_ball (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    diameter t ∈ Metric.ball (0 : ℂ) 1 := by
  have h0' : (t : ℝ) ≠ 0 := by simpa using h0
  have h1' : (t : ℝ) ≠ 1 := by simpa using h1
  have := t.2.1
  have := t.2.2
  rw [mem_ball_iff]
  simp only [diameter, curve_re, curve_im]
  have ha : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0')
  have hb : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1'
  nlinarith

/-- The diameter meets the unit circle at its two ends only. -/
theorem diameter_mem_sphere_iff (t : unitInterval) :
    diameter t ∈ Metric.sphere (0 : ℂ) 1 ↔ t = 0 ∨ t = 1 := by
  rw [mem_sphere_iff]
  simp only [diameter, curve_re, curve_im]
  constructor
  · intro h
    have h' : (t : ℝ) * ((t : ℝ) - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h' with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr (Subtype.ext (by simpa using sub_eq_zero.1 h))
  · rintro (rfl | rfl) <;> norm_num

/-- The diameter is an injective curve. -/
theorem diameter_injective : Function.Injective diameter := by
  intro s t h
  have := congrArg Complex.re h
  simp only [diameter, curve_re] at this
  exact Subtype.ext (by linarith)

/-- The diameter consists of the real numbers between `-1` and `1`. -/
theorem mem_range_diameter {z : ℂ} : z ∈ range diameter ↔ z.im = 0 ∧ |z.re| ≤ 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    have := t.2.1
    have := t.2.2
    simp only [diameter, curve_re, curve_im, true_and]
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [abs_le] at h2
    refine ⟨⟨(z.re + 1) / 2, by constructor <;> linarith⟩, ?_⟩
    apply Complex.ext
    · simp only [diameter, curve_re]; ring
    · simp only [diameter, curve_im]; exact h1.symm

/-! ### The wide edge on the imaginary axis -/

/-- The segment from `-i/4` to `i/4`. -/
def axis : C(unitInterval, ℂ) :=
  curve (fun _ => 0) (fun t => (2 * t - 1) / 4) (by fun_prop) (by fun_prop)

/-- The segment `axis` lies in the open unit disc. -/
theorem axis_mem_ball (t : unitInterval) : axis t ∈ Metric.ball (0 : ℂ) 1 := by
  have := t.2.1
  have := t.2.2
  rw [mem_ball_iff]
  simp only [axis, curve_re, curve_im]
  nlinarith

/-- The segment `axis` is an injective curve. -/
theorem axis_injective : Function.Injective axis := by
  intro s t h
  have := congrArg Complex.im h
  simp only [axis, curve_im] at this
  exact Subtype.ext (by linarith)

/-! ### The four edges at a wide edge -/

/-- The segment from `i/4` to the point `3ε/5 + 4i/5` of the unit circle. -/
def upper (ε : ℝ) : C(unitInterval, ℂ) :=
  curve (fun t => ε * (3 / 5) * t) (fun t => 1 / 4 + 11 / 20 * t) (by fun_prop) (by fun_prop)

/-- The segment from the point `3ε/5 - 4i/5` of the unit circle to `-i/4`. -/
def lower (ε : ℝ) : C(unitInterval, ℂ) :=
  curve (fun t => ε * (3 / 5) * (1 - t)) (fun t => -(4 / 5) + 11 / 20 * t) (by fun_prop)
    (by fun_prop)

/-- The segment `upper ε` starts at the upper end of `axis`. -/
theorem upper_zero (ε : ℝ) : upper ε 0 = axis 1 := by
  apply Complex.ext <;> simp [upper, axis]; norm_num

/-- The segment `lower ε` ends at the lower end of `axis`. -/
theorem lower_one (ε : ℝ) : lower ε 1 = axis 0 := by
  apply Complex.ext <;> simp [lower, axis]; norm_num

/-- For `ε = ±1` the segment `upper ε` lies in the open unit disc, except for its end. -/
theorem upper_mem_ball {ε : ℝ} (hε : ε ^ 2 = 1) (t : unitInterval) (h1 : t ≠ 1) :
    upper ε t ∈ Metric.ball (0 : ℂ) 1 := by
  have h1' : (t : ℝ) ≠ 1 := by simpa using h1
  have ha := t.2.1
  have hb : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 h1'
  rw [mem_ball_iff]
  simp only [upper, curve_re, curve_im]
  have : (ε * (3 / 5) * (t : ℝ)) ^ 2 = 9 / 25 * (t : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, hε]; ring
  rw [this]
  nlinarith

/-- For `ε = ±1` the segment `lower ε` lies in the open unit disc, except for its start. -/
theorem lower_mem_ball {ε : ℝ} (hε : ε ^ 2 = 1) (t : unitInterval) (h0 : t ≠ 0) :
    lower ε t ∈ Metric.ball (0 : ℂ) 1 := by
  have h0' : (t : ℝ) ≠ 0 := by simpa using h0
  have ha : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0')
  have hb := t.2.2
  rw [mem_ball_iff]
  simp only [lower, curve_re, curve_im]
  have : (ε * (3 / 5) * (1 - (t : ℝ))) ^ 2 = 9 / 25 * (1 - (t : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, hε]; ring
  rw [this]
  nlinarith

/-- For `ε = ±1` the segment `upper ε` meets the unit circle at its end only. -/
theorem upper_mem_sphere_iff {ε : ℝ} (hε : ε ^ 2 = 1) (t : unitInterval) :
    upper ε t ∈ Metric.sphere (0 : ℂ) 1 ↔ t = 1 := by
  constructor
  · intro h
    by_contra h1
    have := upper_mem_ball hε t h1
    rw [mem_ball_zero_iff] at this
    rw [mem_sphere_zero_iff_norm] at h
    linarith
  · rintro rfl
    rw [mem_sphere_iff]
    simp only [upper, curve_re, curve_im]
    have : (ε * (3 / 5) * ((1 : unitInterval) : ℝ)) ^ 2 = 9 / 25 := by
      rw [mul_pow, mul_pow, hε]; norm_num
    rw [this]
    norm_num

/-- For `ε = ±1` the segment `lower ε` meets the unit circle at its start only. -/
theorem lower_mem_sphere_iff {ε : ℝ} (hε : ε ^ 2 = 1) (t : unitInterval) :
    lower ε t ∈ Metric.sphere (0 : ℂ) 1 ↔ t = 0 := by
  constructor
  · intro h
    by_contra h0
    have := lower_mem_ball hε t h0
    rw [mem_ball_zero_iff] at this
    rw [mem_sphere_zero_iff_norm] at h
    linarith
  · rintro rfl
    rw [mem_sphere_iff]
    simp only [lower, curve_re, curve_im]
    have : (ε * (3 / 5) * (1 - ((0 : unitInterval) : ℝ))) ^ 2 = 9 / 25 := by
      rw [mul_pow, mul_pow, hε]; norm_num
    rw [this]
    norm_num

/-- Two of the segments `upper ε` meet at equal parameters only, and if they are different
segments, at their common start only. -/
theorem upper_eq_upper {ε ε' : ℝ} {s t : unitInterval} (h : upper ε s = upper ε' t) :
    s = t ∧ (ε = ε' ∨ s = 0) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [upper, curve_re, curve_im] at h1 h2
  have hst : (s : ℝ) = t := by linarith
  refine ⟨Subtype.ext hst, ?_⟩
  rw [hst] at h1
  have : (ε - ε') * (t : ℝ) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Subtype.ext (by simpa [hst] using h))

/-- Two of the segments `lower ε` meet at equal parameters only, and if they are different
segments, at their common end only. -/
theorem lower_eq_lower {ε ε' : ℝ} {s t : unitInterval} (h : lower ε s = lower ε' t) :
    s = t ∧ (ε = ε' ∨ s = 1) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [lower, curve_re, curve_im] at h1 h2
  have hst : (s : ℝ) = t := by linarith
  refine ⟨Subtype.ext hst, ?_⟩
  rw [hst] at h1
  have : (ε - ε') * (1 - (t : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Subtype.ext (by simp only [hst, Set.Icc.coe_one]; linarith))

/-- The segments `upper ε` lie above the segments `lower ε'`. -/
theorem upper_ne_lower (ε ε' : ℝ) (s t : unitInterval) : upper ε s ≠ lower ε' t := by
  intro h
  have h2 := congrArg Complex.im h
  simp only [upper, lower, curve_im] at h2
  have := s.2.1
  have := t.2.2
  linarith

/-- The segment `upper ε` meets `axis` only by starting at its upper end. -/
theorem upper_eq_axis {ε : ℝ} {s t : unitInterval} (h : upper ε s = axis t) : s = 0 ∧ t = 1 := by
  have h2 := congrArg Complex.im h
  simp only [upper, axis, curve_im] at h2
  have := s.2.1
  have := t.2.2
  exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith),
    Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)⟩

/-- The segment `lower ε` meets `axis` only by ending at its lower end. -/
theorem lower_eq_axis {ε : ℝ} {s t : unitInterval} (h : lower ε s = axis t) : s = 1 ∧ t = 0 := by
  have h2 := congrArg Complex.im h
  simp only [lower, axis, curve_im] at h2
  have := s.2.2
  have := t.2.1
  exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith),
    Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)⟩

/-! ### Two arcs joining the ends of the wide edge -/

/-- The parabolic arc from `i/4` to `-i/4` through `ε/4`. -/
def bow (ε : ℝ) : C(unitInterval, ℂ) :=
  curve (fun t => ε * t * (1 - t)) (fun t => (1 - 2 * t) / 4) (by fun_prop) (by fun_prop)

/-- The arc `bow ε` starts at the upper end of `axis`. -/
theorem bow_zero (ε : ℝ) : bow ε 0 = axis 1 := by
  apply Complex.ext <;> simp [bow, axis]; norm_num

/-- The arc `bow ε` ends at the lower end of `axis`. -/
theorem bow_one (ε : ℝ) : bow ε 1 = axis 0 := by
  apply Complex.ext <;> simp [bow, axis]; norm_num

/-- For `ε = ±1` the arc `bow ε` lies in the open unit disc. -/
theorem bow_mem_ball {ε : ℝ} (hε : ε ^ 2 = 1) (t : unitInterval) :
    bow ε t ∈ Metric.ball (0 : ℂ) 1 := by
  have ha := t.2.1
  have hb := t.2.2
  rw [mem_ball_iff]
  simp only [bow, curve_re, curve_im]
  have : (ε * (t : ℝ) * (1 - (t : ℝ))) ^ 2 = ((t : ℝ) * (1 - (t : ℝ))) ^ 2 := by
    rw [mul_assoc, mul_pow, hε, one_mul]
  rw [this]
  have h1 : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg ha (by linarith)
  have h2 : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 := by nlinarith
  nlinarith

/-- For `ε = ±1` the arc `bow ε` does not meet the unit circle. -/
theorem bow_notMem_sphere {ε : ℝ} (hε : ε ^ 2 = 1) (t : unitInterval) :
    bow ε t ∉ Metric.sphere (0 : ℂ) 1 := by
  intro h
  have := bow_mem_ball hε t
  rw [mem_ball_zero_iff] at this
  rw [mem_sphere_zero_iff_norm] at h
  linarith

/-- Two of the arcs `bow ε` meet at equal parameters only, and if they are different arcs, at
their common ends only. -/
theorem bow_eq_bow {ε ε' : ℝ} {s t : unitInterval} (h : bow ε s = bow ε' t) :
    s = t ∧ (ε = ε' ∨ s = 0 ∨ s = 1) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [bow, curve_re, curve_im] at h1 h2
  have hst : (s : ℝ) = t := by linarith
  refine ⟨Subtype.ext hst, ?_⟩
  rw [← hst] at h1
  have : (ε - ε') * ((s : ℝ) * (1 - (s : ℝ))) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (Subtype.ext (by simpa using h)))
    · exact Or.inr (Or.inr (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)))

/-- For `ε ≠ 0` the arc `bow ε` meets `axis` only by starting at its upper end or by ending at
its lower end. -/
theorem bow_eq_axis {ε : ℝ} (hε : ε ≠ 0) {s t : unitInterval} (h : bow ε s = axis t) :
    (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [bow, axis, curve_re, curve_im] at h1 h2
  rw [mul_assoc] at h1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hε) with h | h
  · exact Or.inr ⟨Subtype.ext (by simpa using h),
      Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)⟩
  · exact Or.inl ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith),
      Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)⟩

/-- The middle of the unit interval. -/
def half : unitInterval :=
  ⟨1 / 2, by constructor <;> norm_num⟩

/-- The middle of the arc `bow ε` is the real number `ε / 4`. -/
theorem bow_half (ε : ℝ) : bow ε half = ((ε / 4 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [bow, half]
  ring

/-- A nonzero real number does not lie on `axis`. -/
theorem ofReal_ne_axis {x : ℝ} (hx : x ≠ 0) (t : unitInterval) : (x : ℂ) ≠ axis t := by
  intro h
  have h1 := congrArg Complex.re h
  simp only [axis, curve_re, Complex.ofReal_re] at h1
  exact hx h1

/-! ### The families of edges -/

/-- The four segments joining the ends of the wide edge `axis` to the unit circle: two leave its
end `i/4` and two arrive at its end `-i/4`. -/
def fourEdges : Fin 4 → C(unitInterval, ℂ) :=
  ![upper 1, upper (-1), lower 1, lower (-1)]

/-- The two arcs from the end `i/4` of the wide edge `axis` to its end `-i/4`. -/
def twoEdges : Fin 2 → C(unitInterval, ℂ) :=
  ![bow 1, bow (-1)]

/-- The first of the four edges ends at `3/5 + 4i/5`. -/
theorem fourEdges_zero_one : fourEdges 0 1 = 3 / 5 + 4 / 5 * Complex.I := by
  apply Complex.ext <;> simp [fourEdges, upper]
  norm_num

/-- The second of the four edges ends at `-3/5 + 4i/5`. -/
theorem fourEdges_one_one : fourEdges 1 1 = -(3 / 5) + 4 / 5 * Complex.I := by
  apply Complex.ext <;> simp [fourEdges, upper]
  norm_num

/-- The third of the four edges starts at `3/5 - 4i/5`. -/
theorem fourEdges_two_zero : fourEdges 2 0 = 3 / 5 - 4 / 5 * Complex.I := by
  apply Complex.ext <;> simp [fourEdges, lower]

/-- The fourth of the four edges starts at `-3/5 - 4i/5`. -/
theorem fourEdges_three_zero : fourEdges 3 0 = -(3 / 5) - 4 / 5 * Complex.I := by
  apply Complex.ext <;> simp [fourEdges, lower]

/-- The four edges lie in the open unit disc, except for their ends. -/
theorem fourEdges_mem_ball (i : Fin 4) (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    fourEdges i t ∈ Metric.ball (0 : ℂ) 1 := by
  fin_cases i
  · exact upper_mem_ball (by norm_num) t h1
  · exact upper_mem_ball (by norm_num) t h1
  · exact lower_mem_ball (by norm_num) t h0
  · exact lower_mem_ball (by norm_num) t h0

/-- The four edges meet the unit circle only where the first two of them end and where the
last two of them start. -/
theorem fourEdges_mem_sphere_iff (i : Fin 4) (t : unitInterval) :
    fourEdges i t ∈ Metric.sphere (0 : ℂ) 1 ↔
      ((i = 0 ∨ i = 1) ∧ t = 1) ∨ ((i = 2 ∨ i = 3) ∧ t = 0) := by
  fin_cases i
  · simpa [fourEdges] using upper_mem_sphere_iff (ε := 1) (by norm_num) t
  · simpa [fourEdges] using upper_mem_sphere_iff (ε := -1) (by norm_num) t
  · simpa [fourEdges] using lower_mem_sphere_iff (ε := 1) (by norm_num) t
  · simpa [fourEdges] using lower_mem_sphere_iff (ε := -1) (by norm_num) t

/-- Each of the four edges starts on the unit circle or at the upper end of `axis`. -/
theorem fourEdges_zero (i : Fin 4) :
    fourEdges i 0 ∈ Metric.sphere (0 : ℂ) 1 ∨ fourEdges i 0 = axis 1 := by
  fin_cases i
  · exact Or.inr (upper_zero 1)
  · exact Or.inr (upper_zero (-1))
  · exact Or.inl ((lower_mem_sphere_iff (ε := 1) (by norm_num) 0).2 rfl)
  · exact Or.inl ((lower_mem_sphere_iff (ε := -1) (by norm_num) 0).2 rfl)

/-- Each of the four edges ends on the unit circle or at the lower end of `axis`. -/
theorem fourEdges_one (i : Fin 4) :
    fourEdges i 1 ∈ Metric.sphere (0 : ℂ) 1 ∨ fourEdges i 1 = axis 0 := by
  fin_cases i
  · exact Or.inl ((upper_mem_sphere_iff (ε := 1) (by norm_num) 1).2 rfl)
  · exact Or.inl ((upper_mem_sphere_iff (ε := -1) (by norm_num) 1).2 rfl)
  · exact Or.inr (lower_one 1)
  · exact Or.inr (lower_one (-1))

/-- Each of the four edges meets `axis` only by ending at its lower end or by starting at its
upper end. -/
theorem fourEdges_eq_axis (i : Fin 4) (s t : unitInterval) (h : fourEdges i s = axis t) :
    (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  fin_cases i
  · exact Or.inr (upper_eq_axis h)
  · exact Or.inr (upper_eq_axis h)
  · exact Or.inl (lower_eq_axis h)
  · exact Or.inl (lower_eq_axis h)

/-- The four edges are injective curves, and two of them meet only at an end of `axis`. -/
theorem fourEdges_injective (i i' : Fin 4) (s t : unitInterval)
    (h : fourEdges i s = fourEdges i' t) :
    (i = i' ∧ s = t) ∨ ∃ t', fourEdges i s = axis t' := by
  fin_cases i <;> fin_cases i'
  · exact Or.inl ⟨rfl, (upper_eq_upper h).1⟩
  · obtain ⟨-, h' | rfl⟩ := upper_eq_upper h
    · norm_num at h'
    · exact Or.inr ⟨1, upper_zero 1⟩
  · exact (upper_ne_lower _ _ _ _ h).elim
  · exact (upper_ne_lower _ _ _ _ h).elim
  · obtain ⟨-, h' | rfl⟩ := upper_eq_upper h
    · norm_num at h'
    · exact Or.inr ⟨1, upper_zero (-1)⟩
  · exact Or.inl ⟨rfl, (upper_eq_upper h).1⟩
  · exact (upper_ne_lower _ _ _ _ h).elim
  · exact (upper_ne_lower _ _ _ _ h).elim
  · exact (upper_ne_lower _ _ _ _ h.symm).elim
  · exact (upper_ne_lower _ _ _ _ h.symm).elim
  · exact Or.inl ⟨rfl, (lower_eq_lower h).1⟩
  · obtain ⟨-, h' | rfl⟩ := lower_eq_lower h
    · norm_num at h'
    · exact Or.inr ⟨0, lower_one 1⟩
  · exact (upper_ne_lower _ _ _ _ h.symm).elim
  · exact (upper_ne_lower _ _ _ _ h.symm).elim
  · obtain ⟨-, h' | rfl⟩ := lower_eq_lower h
    · norm_num at h'
    · exact Or.inr ⟨0, lower_one (-1)⟩
  · exact Or.inl ⟨rfl, (lower_eq_lower h).1⟩

/-- The last two of the four edges are those that end at the lower end of `axis`. -/
theorem setOf_fourEdges_one_eq : {i | fourEdges i 1 = axis 0} = {2, 3} := by
  ext i
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  fin_cases i
  · simpa [fourEdges] using fun h => zero_ne_one (upper_eq_axis h).1.symm
  · simpa [fourEdges] using fun h => zero_ne_one (upper_eq_axis h).1.symm
  · simpa [fourEdges] using lower_one 1
  · simpa [fourEdges] using lower_one (-1)

/-- The first two of the four edges are those that start at the upper end of `axis`. -/
theorem setOf_fourEdges_zero_eq : {i | fourEdges i 0 = axis 1} = {0, 1} := by
  ext i
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  fin_cases i
  · simpa [fourEdges] using upper_zero 1
  · simpa [fourEdges] using upper_zero (-1)
  · simpa [fourEdges] using fun h => zero_ne_one (lower_eq_axis h).1
  · simpa [fourEdges] using fun h => zero_ne_one (lower_eq_axis h).1

/-- Exactly two of the four edges end at the lower end of `axis`. -/
theorem ncard_fourEdges_one : {i | fourEdges i 1 = axis 0}.ncard = 2 := by
  rw [setOf_fourEdges_one_eq]
  exact Set.ncard_pair (by decide)

/-- Exactly two of the four edges start at the upper end of `axis`. -/
theorem ncard_fourEdges_zero : {i | fourEdges i 0 = axis 1}.ncard = 2 := by
  rw [setOf_fourEdges_zero_eq]
  exact Set.ncard_pair (by decide)

/-- The two arcs lie in the open unit disc. -/
theorem twoEdges_mem_ball (i : Fin 2) (t : unitInterval) :
    twoEdges i t ∈ Metric.ball (0 : ℂ) 1 := by
  fin_cases i
  · exact bow_mem_ball (by norm_num) t
  · exact bow_mem_ball (by norm_num) t

/-- The two arcs do not meet the unit circle. -/
theorem twoEdges_notMem_sphere (i : Fin 2) (t : unitInterval) :
    twoEdges i t ∉ Metric.sphere (0 : ℂ) 1 := by
  fin_cases i
  · exact bow_notMem_sphere (by norm_num) t
  · exact bow_notMem_sphere (by norm_num) t

/-- The two arcs start at the upper end of `axis`. -/
theorem twoEdges_zero (i : Fin 2) : twoEdges i 0 = axis 1 := by
  fin_cases i
  · exact bow_zero 1
  · exact bow_zero (-1)

/-- The two arcs end at the lower end of `axis`. -/
theorem twoEdges_one (i : Fin 2) : twoEdges i 1 = axis 0 := by
  fin_cases i
  · exact bow_one 1
  · exact bow_one (-1)

/-- Each of the two arcs meets `axis` only by ending at its lower end or by starting at its
upper end. -/
theorem twoEdges_eq_axis (i : Fin 2) (s t : unitInterval) (h : twoEdges i s = axis t) :
    (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  fin_cases i
  · exact bow_eq_axis one_ne_zero h
  · exact bow_eq_axis (by norm_num) h

/-- The two arcs are injective curves, and they meet only at the ends of `axis`. -/
theorem twoEdges_injective (i i' : Fin 2) (s t : unitInterval)
    (h : twoEdges i s = twoEdges i' t) :
    (i = i' ∧ s = t) ∨ ∃ t', twoEdges i s = axis t' := by
  fin_cases i <;> fin_cases i'
  · exact Or.inl ⟨rfl, (bow_eq_bow h).1⟩
  · obtain ⟨-, h' | rfl | rfl⟩ := bow_eq_bow h
    · norm_num at h'
    · exact Or.inr ⟨1, bow_zero 1⟩
    · exact Or.inr ⟨0, bow_one 1⟩
  · obtain ⟨-, h' | rfl | rfl⟩ := bow_eq_bow h
    · norm_num at h'
    · exact Or.inr ⟨1, bow_zero (-1)⟩
    · exact Or.inr ⟨0, bow_one (-1)⟩
  · exact Or.inl ⟨rfl, (bow_eq_bow h).1⟩

/-- Both arcs end at the lower end of `axis`. -/
theorem ncard_twoEdges_one : {i | twoEdges i 1 = axis 0}.ncard = 2 := by
  have : {i | twoEdges i 1 = axis 0} = Set.univ := by
    ext i
    simpa using twoEdges_one i
  rw [this, Set.ncard_univ]
  simp

/-- Both arcs start at the upper end of `axis`. -/
theorem ncard_twoEdges_zero : {i | twoEdges i 0 = axis 1}.ncard = 2 := by
  have : {i | twoEdges i 0 = axis 1} = Set.univ := by
    ext i
    simpa using twoEdges_zero i
  rw [this, Set.ncard_univ]
  simp

/-! ### A circle that crosses the diameter -/

/-- The point `3/4` of the unit interval. -/
def threeQuarters : unitInterval :=
  ⟨3 / 4, by constructor <;> norm_num⟩

/-- The circle of radius `1 / 2` crosses the diameter at the point `1 / 2`. -/
theorem halfCircle_one : halfCircle 1 = diameter threeQuarters := by
  apply Complex.ext <;> simp [halfCircle, diameter, threeQuarters]
  norm_num

end

end KhovanovRozansky.DiscCurves
