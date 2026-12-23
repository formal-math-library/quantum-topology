/-
The polar angle of a curve near grid position for the trefoil diagram of grid number five.
-/
import Canon.Lemmas.Grid.TrefoilFive
import Canon.Lemmas.Grid.NearGrid
import Canon.Lemmas.Braid.AngularForm
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Curves winding around the trefoil diagram of grid number five

The picture of the grid diagram `Grid.Diagram.trefoilFive` is made of ten segments, five vertical
and five horizontal ones, and every one of them runs counterclockwise around the point `(3, 2)`
of the plane.  A closed curve near grid position for this diagram has ten parts, each in a strip
of width one around a segment.  If the angular velocity of the curve about the vertical axis
through `(3, 2)` is positive, it has a polar angle `Θ` about this axis that advances by two full
turns over a period; on each part the angle stays less than a quarter turn away from the
direction in which the segment is seen from the axis.

With this bookkeeping two facts are read off the picture.  Two points of the curve that lie
above each other lie on a vertical and on a horizontal segment that cross, and which of them is
the upper one is given by the sign of `sin (3Θ / 2 - π / 8)`.  In the three directions in which
this sine vanishes, the point of the first turn is the farther one from the axis exactly when
`cos (3Θ / 2 - π / 8) = 1`.  These are the over- and undercrossings and the nesting of the
trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`, turned by the angle
`π / 12`; they are used in `Canon.Lemmas.Grid.TrefoilFiveLink` to move the curve to a trefoil.

## Main definitions and results

* `Grid.Diagram.InBox`, `Grid.Diagram.turnNumber`: the strips around the ten segments, and the
  directions in which the segments are seen from the axis.
* `Grid.Diagram.IsNearGridCurve.closed_even`, `Grid.Diagram.IsNearGridCurve.closed_odd`: the
  closed parts of a curve near grid position for any grid diagram.
* `Grid.Diagram.inBox_of_isNearGridCurve`: the ten parts of a curve near grid position for the
  trefoil diagram lie in the ten strips.
* `Grid.Diagram.height_of_crossing`, `Grid.Diagram.radius_of_equal_height`: the two facts read
  off the picture.
* `Grid.Diagram.exists_int_of_angle_sub`: reduction of an injectivity statement to the first
  turn.
* `Grid.Diagram.exists_winding`: the polar angle of a braided curve near grid position.
-/

open Real
open scoped Manifold ContDiff

namespace Grid

namespace Diagram

/-! ### Signs of the sine and the cosine -/

/-- The sine is nonnegative between `2nπ` and `2nπ + π`. -/
theorem sin_nonneg_of_mem {θ : ℝ} (n : ℤ) (h1 : n * (2 * π) ≤ θ) (h2 : θ ≤ n * (2 * π) + π) :
    0 ≤ sin θ := by
  rw [← Real.sin_sub_int_mul_two_pi θ n]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- The sine is nonpositive between `2nπ - π` and `2nπ`. -/
theorem sin_nonpos_of_mem {θ : ℝ} (n : ℤ) (h1 : n * (2 * π) - π ≤ θ) (h2 : θ ≤ n * (2 * π)) :
    sin θ ≤ 0 := by
  rw [← Real.sin_sub_int_mul_two_pi θ n]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

/-- The sine is positive strictly between `2nπ` and `2nπ + π`. -/
theorem sin_pos_of_mem {θ : ℝ} (n : ℤ) (h1 : n * (2 * π) < θ) (h2 : θ < n * (2 * π) + π) :
    0 < sin θ := by
  rw [← Real.sin_sub_int_mul_two_pi θ n]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- The sine is negative strictly between `2nπ - π` and `2nπ`. -/
theorem sin_neg_of_mem {θ : ℝ} (n : ℤ) (h1 : n * (2 * π) - π < θ) (h2 : θ < n * (2 * π)) :
    sin θ < 0 := by
  rw [← Real.sin_sub_int_mul_two_pi θ n]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

/-- The cosine is nonnegative between `2nπ - π / 2` and `2nπ + π / 2`. -/
theorem cos_nonneg_of_mem {θ : ℝ} (n : ℤ) (h1 : n * (2 * π) - π / 2 ≤ θ)
    (h2 : θ ≤ n * (2 * π) + π / 2) : 0 ≤ cos θ := by
  rw [← Real.cos_sub_int_mul_two_pi θ n]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)

/-- The sine of an angle advanced by an eighth of a turn, in terms of its sine and cosine. -/
theorem sin_add_pi_div_four (θ : ℝ) : sin (θ + π / 4) = (sin θ + cos θ) * (√2 / 2) := by
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- The sine of an angle set back by an eighth of a turn, in terms of its sine and cosine. -/
theorem sin_sub_pi_div_four (θ : ℝ) : sin (θ - π / 4) = (sin θ - cos θ) * (√2 / 2) := by
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- The cosine of an angle measured from a multiple of a quarter turn. -/
theorem cos_sub_quarter (θ : ℝ) (j : ℤ) :
    cos (θ - j * (2 * π)) = cos θ ∧ cos (θ - (π / 2 + j * (2 * π))) = sin θ ∧
      cos (θ - (π + j * (2 * π))) = -cos θ ∧ cos (θ - (3 * π / 2 + j * (2 * π))) = -sin θ := by
  refine ⟨Real.cos_sub_int_mul_two_pi θ j, ?_, ?_, ?_⟩
  · rw [show θ - (π / 2 + j * (2 * π)) = θ - π / 2 - j * (2 * π) by ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi_div_two]
  · rw [show θ - (π + j * (2 * π)) = θ - π - j * (2 * π) by ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]
  · rw [show θ - (3 * π / 2 + j * (2 * π)) = θ - π - π / 2 - j * (2 * π) by ring,
      Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi_div_two, Real.sin_sub_pi]

/-- A continuous angle that starts less than half a turn away from a direction, along a curve
that stays on the side of that direction, stays less than a quarter turn away from it. -/
theorem abs_sub_lt_of_cos_pos {Θ : ℝ → ℝ} (hΘ : Continuous Θ) {a b ν : ℝ}
    (ha : |Θ a - ν| < π) (hcos : ∀ t ∈ Set.Icc a b, 0 < cos (Θ t - ν)) :
    ∀ t ∈ Set.Icc a b, |Θ t - ν| < π / 2 := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have ha' : |Θ a - ν| < π / 2 := by
    by_contra hcon
    have h1 := hcos a ⟨le_rfl, hab⟩
    rw [← Real.cos_abs] at h1
    have h2 := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hcon) (by linarith)
    linarith
  by_contra hcon
  have hg : ContinuousOn (fun t' => |Θ t' - ν|) (Set.Icc a t) :=
    ((hΘ.sub continuous_const).abs).continuousOn
  obtain ⟨t', ht', h'⟩ := intermediate_value_Icc ht.1 hg ⟨ha'.le, not_lt.1 hcon⟩
  have h1 := hcos t' ⟨ht'.1, ht'.2.trans ht.2⟩
  have h2 : |Θ t' - ν| = π / 2 := h'
  rw [← Real.cos_abs, h2, Real.cos_pi_div_two] at h1
  exact lt_irrefl _ h1

/-! ### The ten parts of a curve around the trefoil diagram -/

/-- The position of the `k`-th of the ten segments of the picture of the trefoil diagram of grid
number five, seen from the point `(3, 2)`: the point `(x, y, z)` lies in the open strip of width
one, bounded by lines of the grid, around the `k`-th segment, above the plane if the segment is
vertical and below it if the segment is horizontal. -/
def InBox : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, x, y, z => -3 < x ∧ x < -2 ∧ -2 < y ∧ y < 1 ∧ 0 ≤ z
  | 1, x, y, z => -3 < x ∧ x < 1 ∧ -2 < y ∧ y < -1 ∧ z ≤ 0
  | 2, x, y, z => 0 < x ∧ x < 1 ∧ -2 < y ∧ y < 2 ∧ 0 ≤ z
  | 3, x, y, z => -2 < x ∧ x < 1 ∧ 1 < y ∧ y < 2 ∧ z ≤ 0
  | 4, x, y, z => -2 < x ∧ x < -1 ∧ -1 < y ∧ y < 2 ∧ 0 ≤ z
  | 5, x, y, z => -2 < x ∧ x < 2 ∧ -1 < y ∧ y < 0 ∧ z ≤ 0
  | 6, x, y, z => 1 < x ∧ x < 2 ∧ -1 < y ∧ y < 3 ∧ 0 ≤ z
  | 7, x, y, z => -1 < x ∧ x < 2 ∧ 2 < y ∧ y < 3 ∧ z ≤ 0
  | 8, x, y, z => -1 < x ∧ x < 0 ∧ 0 < y ∧ y < 3 ∧ 0 ≤ z
  | 9, x, y, z => -3 < x ∧ x < 0 ∧ 0 < y ∧ y < 1 ∧ z ≤ 0
  | _, _, _, _ => False

/-- The number of quarter turns, counted along the curve, of the direction around which the
`k`-th segment of the picture of the trefoil diagram of grid number five is seen from the point
`(3, 2)`: the segment lies in the open half-plane of the directions less than a quarter turn away
from the direction of angle `turnNumber k * (π / 2)`. -/
def turnNumber : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 6
  | 5 => 7
  | 6 => 8
  | 7 => 9
  | 8 => 10
  | 9 => 9
  | _ => 0

/-- Two angles a full turn apart, each less than a quarter turn away from a multiple of a quarter
turn: the two multiples differ by three, four or five quarter turns. -/
theorem turnNumber_sub_of_add_two_pi {θ θ' : ℝ} {m m' : ℤ} (h : |θ - m * (π / 2)| < π / 2)
    (h' : |θ' - m' * (π / 2)| < π / 2) (hθ : θ' = θ + 2 * π) : 2 < m' - m ∧ m' - m < 6 := by
  have hπ := Real.pi_pos
  rw [abs_lt] at h h'
  have h1 : π < ((m' : ℝ) - m) * (π / 2) := by linarith
  have h2 : ((m' : ℝ) - m) * (π / 2) < 3 * π := by linarith
  constructor
  · have h3 : (2 : ℝ) < (m' : ℝ) - m := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ π / 2)
      linarith
    exact_mod_cast h3
  · have h3 : (m' : ℝ) - m < 6 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ π / 2)
      linarith
    exact_mod_cast h3

/-- Two points of a curve around the trefoil diagram that lie above each other, on segments seen
from the axis in directions three to five quarter turns apart, lie on two of the segments that
cross in the picture. -/
theorem pair_of_crossing {kt ks : ℕ} (hkt : kt < 10) (hks : ks < 10) {xt yt zt xs ys zs : ℝ}
    (hbt : InBox kt xt yt zt) (hbs : InBox ks xs ys zs)
    (hn1 : 2 < turnNumber ks - turnNumber kt) (hn2 : turnNumber ks - turnNumber kt < 6)
    (hxx : xs = xt) (hyy : ys = yt) :
    (kt = 2 ∧ ks = 5) ∨ (kt = 3 ∧ ks = 8) ∨ (kt = 4 ∧ ks = 9) := by
  subst hxx hyy
  interval_cases kt <;> interval_cases ks <;> simp only [turnNumber] at hn1 hn2 <;>
    first
    | omega
    | decide
    | (simp only [InBox] at hbt hbs
       exfalso
       linarith [hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbs.1, hbs.2.1, hbs.2.2.1,
         hbs.2.2.2.1])

section Core

variable {x y z u Θ : ℝ → ℝ}

/-- **Crossings.**  If two points of a curve around the trefoil diagram, a full turn apart, lie
above each other, then the one on the first turn lies on the side of the plane prescribed by
the sign of `sin (3Θ / 2 - π / 8)` and the other one on the opposite side. -/
theorem height_of_crossing (hu : ∀ t, 0 < u t) (hx : ∀ t, x t = u t * cos (Θ t))
    (hy : ∀ t, y t = u t * sin (Θ t)) {kt ks : ℕ} (hkt : kt < 10) (hks : ks < 10) {s t : ℝ}
    (hbt : InBox kt (x t) (y t) (z t)) (hat : |Θ t - turnNumber kt * (π / 2)| < π / 2)
    (hbs : InBox ks (x s) (y s) (z s)) (has : |Θ s - turnNumber ks * (π / 2)| < π / 2)
    (hΘ : Θ s = Θ t + 2 * π) (hxx : x s = x t) (hyy : y s = y t) :
    (0 < sin (3 / 2 * Θ t - π / 8) ∧ 0 ≤ z t ∧ z s ≤ 0) ∨
      (sin (3 / 2 * Θ t - π / 8) < 0 ∧ z t ≤ 0 ∧ 0 ≤ z s) := by
  have hπ := Real.pi_pos
  obtain ⟨hn1, hn2⟩ := turnNumber_sub_of_add_two_pi hat has hΘ
  have hpair := pair_of_crossing hkt hks hbt hbs hn1 hn2 hxx hyy
  rw [abs_lt] at hat has
  have hcos : cos (Θ t) = x t / u t := by
    rw [hx t]
    field_simp [(hu t).ne']
  have hsin : sin (Θ t) = y t / u t := by
    rw [hy t]
    field_simp [(hu t).ne']
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- the vertical segment number 2 over the horizontal segment number 5
    simp only [InBox, turnNumber] at hbt hbs hat has
    push_cast at hat has
    obtain ⟨-, -, -, -, hzt⟩ := hbt
    obtain ⟨-, -, -, hys, hzs⟩ := hbs
    have h1 : sin (Θ t) < 0 := by
      rw [hsin]
      exact div_neg_of_neg_of_pos (by linarith) (hu t)
    have h2 : Θ t < 2 * π := by
      by_contra hcon
      have := sin_nonneg_of_mem (θ := Θ t) 1 (by push_cast; linarith) (by push_cast; linarith)
      linarith
    refine Or.inl ⟨?_, hzt, hzs⟩
    exact sin_pos_of_mem 1 (by push_cast; linarith) (by push_cast; linarith)
  · -- the horizontal segment number 3 under the vertical segment number 8
    simp only [InBox, turnNumber] at hbt hbs hat has
    push_cast at hat has
    obtain ⟨-, -, hyt, -, hzt⟩ := hbt
    obtain ⟨hxs, hxs', -, -, hzs⟩ := hbs
    have h1 : cos (Θ t) < 0 := by
      rw [hcos]
      exact div_neg_of_neg_of_pos (by linarith) (hu t)
    have h2 : 5 * π / 2 < Θ t := by
      by_contra hcon
      have := cos_nonneg_of_mem (θ := Θ t) 1 (by push_cast; linarith) (by push_cast; linarith)
      linarith
    have h3 : 0 < sin (Θ t + π / 4) := by
      rw [sin_add_pi_div_four, hsin, hcos, ← add_div]
      exact mul_pos (div_pos (by linarith) (hu t)) (by positivity)
    have h4 : Θ t < 11 * π / 4 := by
      by_contra hcon
      have := sin_nonpos_of_mem (θ := Θ t + π / 4) 2 (by push_cast; linarith)
        (by push_cast; linarith)
      linarith
    refine Or.inr ⟨?_, hzt, hzs⟩
    exact sin_neg_of_mem 2 (by push_cast; linarith) (by push_cast; linarith)
  · -- the vertical segment number 4 over the horizontal segment number 9
    simp only [InBox, turnNumber] at hbt hbs hat has
    push_cast at hat has
    obtain ⟨-, hxt, -, -, hzt⟩ := hbt
    obtain ⟨-, -, hys, hys', hzs⟩ := hbs
    have h1 : 0 < sin (Θ t) := by
      rw [hsin]
      exact div_pos (by linarith) (hu t)
    have h2 : Θ t < 3 * π := by
      by_contra hcon
      have := sin_nonpos_of_mem (θ := Θ t) 2 (by push_cast; linarith) (by push_cast; linarith)
      linarith
    have h3 : sin (Θ t + π / 4) < 0 := by
      rw [sin_add_pi_div_four, hsin, hcos, ← add_div]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (hu t)) (by positivity)
    have h4 : 11 * π / 4 < Θ t := by
      by_contra hcon
      have := sin_nonneg_of_mem (θ := Θ t + π / 4) 1 (by push_cast; linarith)
        (by push_cast; linarith)
      linarith
    refine Or.inl ⟨?_, hzt, hzs⟩
    exact sin_pos_of_mem 2 (by push_cast; linarith) (by push_cast; linarith)

/-- A bound for the number of quarter turns of a direction near a given angle. -/
theorem turnNumber_bounds {θ : ℝ} {m a b : ℤ} (h : |θ - m * (π / 2)| < π / 2)
    (ha : a * (π / 2) ≤ θ) (hb : θ ≤ b * (π / 2)) : a - 1 < m ∧ m < b + 1 := by
  have hπ := Real.pi_pos
  rw [abs_lt] at h
  constructor
  · have h3 : ((a : ℝ) - 1) < m := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ π / 2)
      linarith
    exact_mod_cast h3
  · have h3 : (m : ℝ) < b + 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ π / 2)
      linarith
    exact_mod_cast h3

/-- **Equal heights.**  If two points of a curve around the trefoil diagram, a full turn apart,
lie in a direction in which `sin (3Θ / 2 - π / 8)` vanishes, then the point on the first turn is
the farther one from the axis if `cos (3Θ / 2 - π / 8) = 1` and the nearer one if
`cos (3Θ / 2 - π / 8) = -1`. -/
theorem radius_of_equal_height (hu : ∀ t, 0 < u t) (hx : ∀ t, x t = u t * cos (Θ t))
    (hy : ∀ t, y t = u t * sin (Θ t)) {kt ks : ℕ} (hkt : kt < 10) (hks : ks < 10) {s t : ℝ}
    (hbt : InBox kt (x t) (y t) (z t)) (hat : |Θ t - turnNumber kt * (π / 2)| < π / 2)
    (hbs : InBox ks (x s) (y s) (z s)) (has : |Θ s - turnNumber ks * (π / 2)| < π / 2)
    (hΘ : Θ s = Θ t + 2 * π) (hlo : 3 * π / 4 < Θ t) (hhi : Θ t < 3 * π)
    (h0 : sin (3 / 2 * Θ t - π / 8) = 0) :
    (cos (3 / 2 * Θ t - π / 8) = 1 ∧ u s < u t) ∨
      (cos (3 / 2 * Θ t - π / 8) = -1 ∧ u t < u s) := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
  have hm1 : 1 < m := by
    have h : (1 : ℝ) < m := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hπ.le
      linarith
    exact_mod_cast h
  have hm5 : m < 5 := by
    have h : (m : ℝ) < 5 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hπ.le
      linarith
    exact_mod_cast h
  have hcs : cos (Θ s) = cos (Θ t) := by rw [hΘ, Real.cos_add_two_pi]
  have hss : sin (Θ s) = sin (Θ t) := by rw [hΘ, Real.sin_add_two_pi]
  have hxs : x s = u s * cos (Θ t) := by rw [hx s, hcs]
  have hys : y s = u s * sin (Θ t) := by rw [hy s, hss]
  have hcos : cos (Θ t) = x t / u t := by
    rw [hx t]
    field_simp [(hu t).ne']
  have hsin : sin (Θ t) = y t / u t := by
    rw [hy t]
    field_simp [(hu t).ne']
  interval_cases m
  · -- the direction of angle `17π / 12`
    have hΘt : Θ t = 17 * π / 12 := by
      push_cast at hm
      linarith
    have hφ : cos (3 / 2 * Θ t - π / 8) = 1 := by
      rw [← hm]
      push_cast
      exact Real.cos_two_pi
    have h1 : sin (Θ t) < cos (Θ t) := by
      have h := sin_neg_of_mem (θ := Θ t - π / 4) 1 (by push_cast; linarith)
        (by push_cast; linarith)
      rw [sin_sub_pi_div_four] at h
      by_contra hcon
      have := mul_nonneg (sub_nonneg.2 (not_lt.1 hcon)) (by positivity : (0 : ℝ) ≤ √2 / 2)
      linarith
    have h2 : y t < x t := by
      rw [hx t, hy t]
      exact mul_lt_mul_of_pos_left h1 (hu t)
    have h3 : y s < x s := by
      rw [hxs, hys]
      exact mul_lt_mul_of_pos_left h1 (hu s)
    obtain ⟨ht1, ht2⟩ := turnNumber_bounds (a := 2) (b := 3) hat (by push_cast; linarith)
      (by push_cast; linarith)
    obtain ⟨hs1, hs2⟩ := turnNumber_bounds (a := 6) (b := 7) has (by push_cast; linarith)
      (by push_cast; linarith)
    have hk : kt = 0 ∨ kt = 1 := by
      interval_cases kt <;> simp only [turnNumber] at ht1 ht2 <;> omega
    have hk' : ks = 4 ∨ ks = 5 := by
      interval_cases ks <;> simp only [turnNumber] at hs1 hs2 <;> omega
    have h4 : y t < -1 ∧ -1 < y s := by
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;>
        simp only [InBox] at hbt hbs <;>
        exact ⟨by linarith [hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbs.1, hbs.2.1, hbs.2.2.1,
          hbs.2.2.2.1], by linarith [hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbs.1, hbs.2.1,
          hbs.2.2.1, hbs.2.2.2.1]⟩
    have h5 : sin (Θ t) < 0 := by
      rw [hsin]
      exact div_neg_of_neg_of_pos (by linarith) (hu t)
    refine Or.inl ⟨hφ, ?_⟩
    by_contra hcon
    have := mul_le_mul_of_nonpos_right (not_lt.1 hcon) h5.le
    rw [← hy t, ← hys] at this
    linarith
  · -- the direction of angle `25π / 12`
    have hΘt : Θ t = 25 * π / 12 := by
      push_cast at hm
      linarith
    have hφ : cos (3 / 2 * Θ t - π / 8) = -1 := by
      rw [← hm]
      push_cast
      rw [show (3 : ℝ) * π = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]
    have h1 : sin (Θ t) < cos (Θ t) := by
      have h := sin_neg_of_mem (θ := Θ t - π / 4) 1 (by push_cast; linarith)
        (by push_cast; linarith)
      rw [sin_sub_pi_div_four] at h
      by_contra hcon
      have := mul_nonneg (sub_nonneg.2 (not_lt.1 hcon)) (by positivity : (0 : ℝ) ≤ √2 / 2)
      linarith
    have h1' : 0 < sin (Θ t) :=
      sin_pos_of_mem 1 (by push_cast; linarith) (by push_cast; linarith)
    have h2 : y t < x t := by
      rw [hx t, hy t]
      exact mul_lt_mul_of_pos_left h1 (hu t)
    have h3 : y s < x s := by
      rw [hxs, hys]
      exact mul_lt_mul_of_pos_left h1 (hu s)
    have h2' : 0 < y t := by
      rw [hy t]
      exact mul_pos (hu t) h1'
    have h3' : 0 < y s := by
      rw [hys]
      exact mul_pos (hu s) h1'
    obtain ⟨ht1, ht2⟩ := turnNumber_bounds (a := 4) (b := 5) hat (by push_cast; linarith)
      (by push_cast; linarith)
    obtain ⟨hs1, hs2⟩ := turnNumber_bounds (a := 8) (b := 9) has (by push_cast; linarith)
      (by push_cast; linarith)
    have hk : kt = 2 ∨ kt = 3 := by
      interval_cases kt <;> simp only [turnNumber] at ht1 ht2 <;> omega
    have hk' : ks = 6 ∨ ks = 7 ∨ ks = 9 := by
      interval_cases ks <;> simp only [turnNumber] at hs1 hs2 <;> omega
    have h4 : x t < 1 ∧ 1 < x s := by
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;>
        simp only [InBox] at hbt hbs <;>
        exact ⟨by linarith [hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbs.1, hbs.2.1, hbs.2.2.1,
          hbs.2.2.2.1], by linarith [hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbs.1, hbs.2.1,
          hbs.2.2.1, hbs.2.2.2.1]⟩
    have h5 : 0 < cos (Θ t) := by linarith
    refine Or.inr ⟨hφ, ?_⟩
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) h5.le
    rw [← hx t, ← hxs] at this
    linarith
  · -- the direction of angle `11π / 4`
    have hΘt : Θ t = 11 * π / 4 := by
      push_cast at hm
      linarith
    have hφ : cos (3 / 2 * Θ t - π / 8) = 1 := by
      rw [← hm]
      push_cast
      rw [show (4 : ℝ) * π = 2 * π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_two_pi]
    have h1 : sin (Θ t) + cos (Θ t) = 0 := by
      have h : sin (Θ t + π / 4) = 0 := by
        rw [hΘt, show 11 * π / 4 + π / 4 = π + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi]
      rw [sin_add_pi_div_four] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (by positivity)
    have h2 : y t = -x t := by
      rw [hx t, hy t]
      linear_combination u t * h1
    have h3 : y s = -x s := by
      rw [hxs, hys]
      linear_combination u s * h1
    obtain ⟨ht1, ht2⟩ := turnNumber_bounds (a := 5) (b := 6) hat (by push_cast; linarith)
      (by push_cast; linarith)
    obtain ⟨hs1, hs2⟩ := turnNumber_bounds (a := 9) (b := 10) has (by push_cast; linarith)
      (by push_cast; linarith)
    have hk : kt = 3 ∨ kt = 4 := by
      interval_cases kt <;> simp only [turnNumber] at ht1 ht2 <;> omega
    have hk' : ks = 7 ∨ ks = 8 ∨ ks = 9 := by
      interval_cases ks <;> simp only [turnNumber] at hs1 hs2 <;> omega
    have h4 : y s < 1 ∧ 1 < y t := by
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;>
        simp only [InBox] at hbt hbs <;>
        exact ⟨by linarith [hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbs.1, hbs.2.1, hbs.2.2.1,
          hbs.2.2.2.1], by linarith [hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1, hbs.1, hbs.2.1,
          hbs.2.2.1, hbs.2.2.2.1]⟩
    have h5 : 0 < sin (Θ t) := by
      rw [hsin]
      exact div_pos (by linarith) (hu t)
    refine Or.inl ⟨hφ, ?_⟩
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) h5.le
    rw [← hy t, ← hys] at this
    linarith

end Core

/-! ### The closed parts of a curve near grid position -/

section Closed

variable {n : ℕ} {G : Diagram n} {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A real function on an interval whose derivative, multiplied by a fixed number, is positive in
the interior of the interval takes on the interval values between its values at the ends. -/
theorem mem_uIcc_of_mul_deriv_pos {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Ioo a b, 0 < m * deriv f t) {s : ℝ}
    (hs : s ∈ Set.Icc a b) : f s ∈ Set.uIcc (f a) (f b) := by
  have hg : StrictMonoOn (fun t => m * f t) (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_const.mul hf)
    intro t ht
    rw [interior_Icc] at ht
    have h1 : deriv (fun y => m * f y) t = m * deriv f t := deriv_const_mul_field m
    have h2 := h t ht
    rw [← h1] at h2
    exact h2
  have h1 : m * f a ≤ m * f s := hg.monotoneOn ⟨le_rfl, hab.le⟩ hs hs.1
  have h2 : m * f s ≤ m * f b := hg.monotoneOn hs ⟨hab.le, le_rfl⟩ hs.2
  have hm : m ≠ 0 := by
    rintro rfl
    have := h ((a + b) / 2) ⟨by linarith, by linarith⟩
    simp at this
  rw [Set.mem_uIcc]
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · exact Or.inr ⟨(mul_le_mul_left_of_neg hneg).1 h2, (mul_le_mul_left_of_neg hneg).1 h1⟩
  · exact Or.inl ⟨le_of_mul_le_mul_left h1 hpos, le_of_mul_le_mul_left h2 hpos⟩

/-- Along the part number `2q`, ends included, a continuous curve near grid position stays less
than half a unit away from the vertical line of its column, between the levels of the `X` and of
the `O` of the column, and does not go below the plane. -/
theorem IsNearGridCurve.closed_even (h : G.IsNearGridCurve i c) (hc : Continuous c) (q : ℤ)
    {s : ℝ} (hs : s ∈ Set.Icc (2 * q * (π / Function.minimalPeriod G.next i))
      ((2 * q + 1) * (π / Function.minimalPeriod G.next i))) :
    |c s 0 - (((G.next ^ q) i : ℕ) + 1 / 2)| < 1 / 2 ∧
      c s 1 ∈ Set.uIcc (((G.X ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2)
        ((G.O ((G.next ^ q) i) : ℕ) + 1 / 2) ∧ 0 ≤ c s 2 := by
  have he := partLength_pos G i
  have hab : 2 * q * (π / Function.minimalPeriod G.next i) <
      (2 * q + 1) * (π / Function.minimalPeriod G.next i) := by nlinarith
  have hmem := mem_uIcc_of_mul_deriv_pos (f := fun t => c t 1) hab
    (continuous_coord hc 1).continuousOn (fun t ht => ((h q).2.2.1 t ht).2.1) hs
  simp only [(h q).1.2.1, (h q).2.1.2.1] at hmem
  refine ⟨?_, hmem, ?_⟩
  · rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, (h q).1.1, sub_self, abs_zero]
      norm_num
    rcases hs.2.eq_or_lt with h2 | h2
    · rw [h2, (h q).2.1.1, sub_self, abs_zero]
      norm_num
    exact ((h q).2.2.1 s ⟨h1, h2⟩).1
  · rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1, (h q).1.2.2]
    rcases hs.2.eq_or_lt with h2 | h2
    · rw [h2, (h q).2.1.2.2]
    exact ((h q).2.2.1 s ⟨h1, h2⟩).2.2.le

/-- Along the part number `2q + 1`, ends included, a continuous curve near grid position stays
less than half a unit away from the horizontal line of its row, between the columns that the part
joins, and does not go above the plane. -/
theorem IsNearGridCurve.closed_odd (h : G.IsNearGridCurve i c) (hc : Continuous c) (q : ℤ)
    {s : ℝ} (hs : s ∈ Set.Icc ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    |c s 1 - ((G.O ((G.next ^ q) i) : ℕ) + 1 / 2)| < 1 / 2 ∧
      c s 0 ∈ Set.uIcc ((((G.next ^ q) i : ℕ) : ℝ) + 1 / 2)
        (((G.next ^ (q + 1)) i : ℕ) + 1 / 2) ∧ c s 2 ≤ 0 := by
  have he := partLength_pos G i
  have hab : (2 * q + 1) * (π / Function.minimalPeriod G.next i) <
      (2 * q + 2) * (π / Function.minimalPeriod G.next i) := by nlinarith
  have hend : (2 * (q : ℝ) + 2) * (π / Function.minimalPeriod G.next i) =
      2 * ((q + 1 : ℤ) : ℝ) * (π / Function.minimalPeriod G.next i) := by
    push_cast
    ring
  have h0 : c ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) 0 =
      ((G.next ^ (q + 1)) i : ℕ) + 1 / 2 := by
    rw [hend]
    exact (h (q + 1)).1.1
  have h1 : c ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) 1 =
      (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 := by
    rw [hend, (h (q + 1)).1.2.1, next_zpow_add_one, X_next]
  have h2 : c ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) 2 = 0 := by
    rw [hend]
    exact (h (q + 1)).1.2.2
  have hmem := mem_uIcc_of_mul_deriv_pos (f := fun t => c t 0) hab
    (continuous_coord hc 0).continuousOn (fun t ht => ((h q).2.2.2 t ht).2.1) hs
  simp only [(h q).2.1.1, h0] at hmem
  refine ⟨?_, hmem, ?_⟩
  · rcases hs.1.eq_or_lt with h3 | h3
    · rw [← h3, (h q).2.1.2.1, sub_self, abs_zero]
      norm_num
    rcases hs.2.eq_or_lt with h4 | h4
    · rw [h4, h1, sub_self, abs_zero]
      norm_num
    exact ((h q).2.2.2 s ⟨h3, h4⟩).1
  · rcases hs.1.eq_or_lt with h3 | h3
    · rw [← h3, (h q).2.1.2.2]
    rcases hs.2.eq_or_lt with h4 | h4
    · rw [h4, h2]
    exact ((h q).2.2.2 s ⟨h3, h4⟩).2.2.le

end Closed

/-! ### The trefoil diagram of grid number five -/

/-- The link of the trefoil diagram of grid number five passes through all five columns. -/
theorem trefoilFive_minimalPeriod : Function.minimalPeriod trefoilFive.next 0 = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact Function.minimalPeriod_eq_prime (by decide) (by decide)

variable {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The ten parts of a curve near grid position for the trefoil diagram of grid number five lie
in the strips around the ten segments of the picture of the diagram. -/
theorem inBox_of_isNearGridCurve (hg : trefoilFive.IsNearGridCurve 0 c) (hc : Continuous c)
    {k : ℕ} (hk : k < 10) {t : ℝ} (h1 : k * (π / 5) ≤ t) (h2 : t ≤ (k + 1) * (π / 5)) :
    InBox k (c t 0 - 3) (c t 1 - 2) (c t 2) := by
  have hp : ((Function.minimalPeriod trefoilFive.next 0 : ℕ) : ℝ) = 5 := by
    rw [trefoilFive_minimalPeriod]
    norm_num
  have heven : ∀ (q : ℤ) (j X : ℕ), ((trefoilFive.next ^ q) 0 : ℕ) = j →
      (trefoilFive.X ((trefoilFive.next ^ q) 0) : ℕ) = X → 2 * (q : ℝ) * (π / 5) ≤ t →
      t ≤ (2 * q + 1) * (π / 5) →
      |c t 0 - (j + 1 / 2)| < 1 / 2 ∧ c t 1 ∈ Set.uIcc ((X : ℝ) + 1 / 2) (j + 1 / 2) ∧
        0 ≤ c t 2 := by
    intro q j X hj hX h3 h4
    have h := hg.closed_even hc q (s := t) (by rw [hp]; exact ⟨h3, h4⟩)
    have hO : (trefoilFive.O ((trefoilFive.next ^ q) 0) : ℕ) = j := hj
    rw [hj, hX, hO] at h
    exact h
  have hodd : ∀ (q : ℤ) (j j' : ℕ), ((trefoilFive.next ^ q) 0 : ℕ) = j →
      ((trefoilFive.next ^ (q + 1)) 0 : ℕ) = j' → (2 * (q : ℝ) + 1) * (π / 5) ≤ t →
      t ≤ (2 * q + 2) * (π / 5) →
      |c t 1 - (j + 1 / 2)| < 1 / 2 ∧ c t 0 ∈ Set.uIcc ((j : ℝ) + 1 / 2) (j' + 1 / 2) ∧
        c t 2 ≤ 0 := by
    intro q j j' hj hj' h3 h4
    have h := hg.closed_odd hc q (s := t) (by rw [hp]; exact ⟨h3, h4⟩)
    have hO : (trefoilFive.O ((trefoilFive.next ^ q) 0) : ℕ) = j := hj
    rw [hj, hj', hO] at h
    exact h
  interval_cases k
  · obtain ⟨ha, hb, hz⟩ := heven 0 0 2 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨by linarith, by linarith, ?_, ?_, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := hodd 0 0 3 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨?_, ?_, by linarith, by linarith, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := heven 1 3 0 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨by linarith, by linarith, ?_, ?_, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := hodd 1 3 1 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨?_, ?_, by linarith, by linarith, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := heven 2 1 3 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨by linarith, by linarith, ?_, ?_, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := hodd 2 1 4 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨?_, ?_, by linarith, by linarith, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := heven 3 4 1 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨by linarith, by linarith, ?_, ?_, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := hodd 3 4 2 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨?_, ?_, by linarith, by linarith, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := heven 4 2 4 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨by linarith, by linarith, ?_, ?_, hz⟩ <;> rcases hb with hb | hb <;> linarith
  · obtain ⟨ha, hb, hz⟩ := hodd 4 2 0 (by decide) (by decide)
      (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith)
    rw [abs_lt] at ha
    rw [Set.mem_uIcc] at hb
    simp only [InBox]
    norm_num at ha hb ⊢
    refine ⟨?_, ?_, by linarith, by linarith, hz⟩ <;> rcases hb with hb | hb <;> linarith

/-! ### The angle along a curve around the trefoil diagram -/

/-- A point in the strip around the `k`-th segment of the picture of the trefoil diagram is seen
from the axis less than a quarter turn away from the direction of that segment. -/
theorem cos_sub_turnNumber_pos {x y z u θ : ℝ} (hu : 0 < u) (hx : x = u * cos θ)
    (hy : y = u * sin θ) {k : ℕ} (hk : k < 10) (hb : InBox k x y z) :
    0 < cos (θ - turnNumber k * (π / 2)) := by
  have hc : cos θ = x / u := by
    rw [hx]
    field_simp [hu.ne']
  have hs : sin θ = y / u := by
    rw [hy]
    field_simp [hu.ne']
  interval_cases k <;> simp only [InBox, turnNumber] at hb ⊢
  · rw [show θ - ((2 : ℤ) : ℝ) * (π / 2) = θ - (π + ((0 : ℤ) : ℝ) * (2 * π)) by push_cast; ring,
      (cos_sub_quarter θ 0).2.2.1, hc, neg_pos]
    exact div_neg_of_neg_of_pos (by linarith [hb.2.1]) hu
  · rw [show θ - ((3 : ℤ) : ℝ) * (π / 2) = θ - (3 * π / 2 + ((0 : ℤ) : ℝ) * (2 * π)) by
      push_cast; ring, (cos_sub_quarter θ 0).2.2.2, hs, neg_pos]
    exact div_neg_of_neg_of_pos (by linarith [hb.2.2.2.1]) hu
  · rw [show θ - ((4 : ℤ) : ℝ) * (π / 2) = θ - ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (cos_sub_quarter θ 1).1, hc]
    exact div_pos (by linarith [hb.1]) hu
  · rw [show θ - ((5 : ℤ) : ℝ) * (π / 2) = θ - (π / 2 + ((1 : ℤ) : ℝ) * (2 * π)) by
      push_cast; ring, (cos_sub_quarter θ 1).2.1, hs]
    exact div_pos (by linarith [hb.2.2.1]) hu
  · rw [show θ - ((6 : ℤ) : ℝ) * (π / 2) = θ - (π + ((1 : ℤ) : ℝ) * (2 * π)) by push_cast; ring,
      (cos_sub_quarter θ 1).2.2.1, hc, neg_pos]
    exact div_neg_of_neg_of_pos (by linarith [hb.2.1]) hu
  · rw [show θ - ((7 : ℤ) : ℝ) * (π / 2) = θ - (3 * π / 2 + ((1 : ℤ) : ℝ) * (2 * π)) by
      push_cast; ring, (cos_sub_quarter θ 1).2.2.2, hs, neg_pos]
    exact div_neg_of_neg_of_pos (by linarith [hb.2.2.2.1]) hu
  · rw [show θ - ((8 : ℤ) : ℝ) * (π / 2) = θ - ((2 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (cos_sub_quarter θ 2).1, hc]
    exact div_pos (by linarith [hb.1]) hu
  · rw [show θ - ((9 : ℤ) : ℝ) * (π / 2) = θ - (π / 2 + ((2 : ℤ) : ℝ) * (2 * π)) by
      push_cast; ring, (cos_sub_quarter θ 2).2.1, hs]
    exact div_pos (by linarith [hb.2.2.1]) hu
  · rw [show θ - ((10 : ℤ) : ℝ) * (π / 2) = θ - (π + ((2 : ℤ) : ℝ) * (2 * π)) by
      push_cast; ring, (cos_sub_quarter θ 2).2.2.1, hc, neg_pos]
    exact div_neg_of_neg_of_pos (by linarith [hb.2.1]) hu
  · rw [show θ - ((9 : ℤ) : ℝ) * (π / 2) = θ - (π / 2 + ((2 : ℤ) : ℝ) * (2 * π)) by
      push_cast; ring, (cos_sub_quarter θ 2).2.1, hs]
    exact div_pos (by linarith [hb.2.2.1]) hu

/-- **The angle along the ten parts.**  Along a curve around the trefoil diagram whose ten parts
lie in the strips around the segments of the picture, a continuous polar angle about the axis
that starts less than a quarter turn away from the direction of the first segment stays, on the
`k`-th part, less than a quarter turn away from the direction of the `k`-th segment. -/
theorem turn_of_inBox {x y z u Θ : ℝ → ℝ} (hΘ : Continuous Θ) (hu : ∀ t, 0 < u t)
    (hx : ∀ t, x t = u t * cos (Θ t)) (hy : ∀ t, y t = u t * sin (Θ t))
    (hbox : ∀ k : ℕ, k < 10 → ∀ t, (k : ℝ) * (π / 5) ≤ t → t ≤ (k + 1) * (π / 5) →
      InBox k (x t) (y t) (z t))
    (h0 : |Θ 0 - π| < π / 2) (k : ℕ) (hk : k < 10) (t : ℝ) (h1 : (k : ℝ) * (π / 5) ≤ t)
    (h2 : t ≤ (k + 1) * (π / 5)) : |Θ t - turnNumber k * (π / 2)| < π / 2 := by
  have hπ := Real.pi_pos
  induction k generalizing t with
  | zero =>
    refine abs_sub_lt_of_cos_pos hΘ (a := ((0 : ℕ) : ℝ) * (π / 5))
      (b := (((0 : ℕ) : ℝ) + 1) * (π / 5)) ?_ (fun t' ht' => ?_) t ⟨h1, h2⟩
    · simp only [turnNumber]
      push_cast
      rw [zero_mul, show (2 : ℝ) * (π / 2) = π by ring]
      linarith
    · exact cos_sub_turnNumber_pos (hu t') (hx t') (hy t') hk (hbox 0 hk t' ht'.1 ht'.2)
  | succ k ih =>
    have ih' := ih (by omega) (((k + 1 : ℕ) : ℝ) * (π / 5)) (by push_cast; linarith)
      (by push_cast; linarith)
    refine abs_sub_lt_of_cos_pos hΘ (a := ((k + 1 : ℕ) : ℝ) * (π / 5))
      (b := (((k + 1 : ℕ) : ℝ) + 1) * (π / 5)) ?_ (fun t' ht' => ?_) t ⟨h1, h2⟩
    · have hk' : k < 9 := by omega
      have hd : |((turnNumber (k + 1) : ℤ) : ℝ) - turnNumber k| ≤ 1 := by
        interval_cases k <;> simp only [turnNumber] <;> norm_num
      rw [abs_lt] at ih' ⊢
      rw [abs_le] at hd
      constructor <;> nlinarith
    · exact cos_sub_turnNumber_pos (hu t') (hx t') (hy t') hk
        (hbox (k + 1) hk t' ht'.1 ht'.2)

/-- Two points of the plane with the same polar coordinates up to full turns: equal positive
radii and angles that differ by a multiple of a full turn. -/
theorem eq_and_exists_int_of_polar {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hc : r * cos θ = r' * cos θ') (hs : r * sin θ = r' * sin θ') :
    r = r' ∧ ∃ m : ℤ, θ - θ' = m * (2 * π) := by
  have h1 : r ^ 2 = r' ^ 2 := by
    have e1 : r ^ 2 = (r * cos θ) ^ 2 + (r * sin θ) ^ 2 := by
      linear_combination (-(r ^ 2)) * sin_sq_add_cos_sq θ
    have e2 : r' ^ 2 = (r' * cos θ') ^ 2 + (r' * sin θ') ^ 2 := by
      linear_combination (-(r' ^ 2)) * sin_sq_add_cos_sq θ'
    rw [e1, e2, hc, hs]
  have h2 : r = r' := by nlinarith
  subst h2
  exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr.ne' hc)
    (mul_left_cancel₀ hr.ne' hs)⟩

/-- **Reduction to the first turn.**  Let `Θ` be a strictly increasing angle that advances by two
full turns over a period `2π`, and let `F` be a `2π`-periodic map that separates any two
parameters of `[0, 2π)` whose angles are a full turn apart.  If `F` takes the same value at two
parameters whose angles differ by a multiple of a full turn, then the parameters differ by a
multiple of `2π`. -/
theorem exists_int_of_angle_sub {α : Type*} {F : ℝ → α} {Θ : ℝ → ℝ}
    (hF : Function.Periodic F (2 * π)) (hmono : StrictMono Θ)
    (hper : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π)
    (hcore : ∀ s t, 0 ≤ t → t < 2 * π → 0 ≤ s → s < 2 * π → Θ s = Θ t + 2 * π → F s ≠ F t)
    {s t : ℝ} {m : ℤ} (h : Θ s - Θ t = m * (2 * π)) (hst : F s = F t) :
    ∃ j : ℤ, s - t = j * (2 * π) := by
  have hπ := Real.pi_pos
  have hper' : ∀ (t : ℝ) (j : ℤ), Θ (t + j * (2 * π)) = Θ t + j * (4 * π) := by
    intro t j
    have h1 : Θ (t + j * (2 * π)) / 2 = Θ t / 2 + j * (2 * π) :=
      Knot.Link.add_int_mul_two_pi_of_add_two_pi (φ := fun t => Θ t / 2)
        (fun t => by simp only [hper t]; ring) t j
    linarith
  -- the parameters modulo the period
  set a : ℤ := ⌊s / (2 * π)⌋ with hadef
  set b : ℤ := ⌊t / (2 * π)⌋ with hbdef
  have ha1 : (a : ℝ) * (2 * π) ≤ s := by
    have := Int.floor_le (s / (2 * π))
    rwa [le_div_iff₀ (by positivity)] at this
  have ha2 : s < (a + 1) * (2 * π) := by
    have := Int.lt_floor_add_one (s / (2 * π))
    rwa [div_lt_iff₀ (by positivity)] at this
  have hb1 : (b : ℝ) * (2 * π) ≤ t := by
    have := Int.floor_le (t / (2 * π))
    rwa [le_div_iff₀ (by positivity)] at this
  have hb2 : t < (b + 1) * (2 * π) := by
    have := Int.lt_floor_add_one (t / (2 * π))
    rwa [div_lt_iff₀ (by positivity)] at this
  set s₀ : ℝ := s + ((-a : ℤ) : ℝ) * (2 * π) with hs₀
  set t₀ : ℝ := t + ((-b : ℤ) : ℝ) * (2 * π) with ht₀
  have hs0 : 0 ≤ s₀ := by rw [hs₀]; push_cast; linarith
  have hs1 : s₀ < 2 * π := by rw [hs₀]; push_cast; linarith
  have ht0 : 0 ≤ t₀ := by rw [ht₀]; push_cast; linarith
  have ht1 : t₀ < 2 * π := by rw [ht₀]; push_cast; linarith
  have hFs : F s₀ = F s := hF.int_mul (-a) s
  have hFt : F t₀ = F t := hF.int_mul (-b) t
  have hΘs : Θ s₀ = Θ s + ((-a : ℤ) : ℝ) * (4 * π) := hper' s (-a)
  have hΘt : Θ t₀ = Θ t + ((-b : ℤ) : ℝ) * (4 * π) := hper' t (-b)
  have hdiff : Θ s₀ - Θ t₀ = ((m - 2 * a + 2 * b : ℤ) : ℝ) * (2 * π) := by
    rw [hΘs, hΘt]
    push_cast
    linarith
  -- the angles of the reduced parameters lie within two full turns
  have hrange : ∀ r : ℝ, 0 ≤ r → r < 2 * π → Θ 0 ≤ Θ r ∧ Θ r < Θ 0 + 4 * π := by
    intro r hr0 hr1
    refine ⟨hmono.monotone hr0, ?_⟩
    have := hmono hr1
    rw [show (2 : ℝ) * π = 0 + 2 * π by ring, hper 0] at this
    exact this
  obtain ⟨hs2, hs3⟩ := hrange s₀ hs0 hs1
  obtain ⟨ht2, ht3⟩ := hrange t₀ ht0 ht1
  have hm1 : -2 < m - 2 * a + 2 * b := by
    have h1 : (-2 : ℝ) < ((m - 2 * a + 2 * b : ℤ) : ℝ) := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith
    exact_mod_cast h1
  have hm2 : m - 2 * a + 2 * b < 2 := by
    have h1 : ((m - 2 * a + 2 * b : ℤ) : ℝ) < 2 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith
    exact_mod_cast h1
  have hcases : m - 2 * a + 2 * b = -1 ∨ m - 2 * a + 2 * b = 0 ∨ m - 2 * a + 2 * b = 1 := by
    omega
  rcases hcases with h1 | h1 | h1
  · rw [h1] at hdiff
    push_cast at hdiff
    exact absurd (by rw [hFs, hFt, hst]) (hcore t₀ s₀ hs0 hs1 ht0 ht1 (by linarith))
  · rw [h1] at hdiff
    push_cast at hdiff
    have h2 : s₀ = t₀ := hmono.injective (by linarith)
    refine ⟨a - b, ?_⟩
    rw [hs₀, ht₀] at h2
    push_cast at h2 ⊢
    linarith
  · rw [h1] at hdiff
    push_cast at hdiff
    exact absurd (by rw [hFs, hFt, hst]) (hcore s₀ t₀ ht0 ht1 hs0 hs1 (by linarith))

/-- **The polar angle of a curve around the trefoil diagram.**  A smooth closed curve near grid
position for the trefoil diagram of grid number five, whose angular velocity about the vertical
axis through the point `(3, 2)` is positive, has a smooth polar angle `Θ` about this axis, with
positive derivative, that advances by two full turns over a period, starts between `3π / 4` and
`π`, and stays on the `k`-th part of the curve less than a quarter turn away from the direction
of the `k`-th segment of the picture; the distance `u` from the axis is positive and periodic. -/
theorem exists_winding {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c (2 * π)) (hg : trefoilFive.IsNearGridCurve 0 c)
    (hW : ∀ t, 0 < (c t 0 - 3) * deriv (fun t => c t 1) t -
      (c t 1 - 2) * deriv (fun t => c t 0) t) :
    ∃ Θ u w : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ (∀ t, HasDerivAt Θ (w t) t) ∧ (∀ t, 0 < w t) ∧
      (∀ t, Θ (t + 2 * π) = Θ t + 4 * π) ∧ 3 * π / 4 < Θ 0 ∧ Θ 0 < π ∧ (∀ t, 0 < u t) ∧
      (∀ t, c t 0 - 3 = u t * cos (Θ t)) ∧ (∀ t, c t 1 - 2 = u t * sin (Θ t)) ∧
      Function.Periodic u (2 * π) ∧
      ∀ k : ℕ, k < 10 → ∀ t, (k : ℝ) * (π / 5) ≤ t → t ≤ (k + 1) * (π / 5) →
        |Θ t - turnNumber k * (π / 2)| < π / 2 := by
  have hπ := Real.pi_pos
  have hcc : Continuous c := hc.continuous
  have hxs : ContDiff ℝ ∞ fun t => c t 0 - 3 := (contDiff_euclidean.1 hc 0).sub contDiff_const
  have hys : ContDiff ℝ ∞ fun t => c t 1 - 2 := (contDiff_euclidean.1 hc 1).sub contDiff_const
  have hxp : Function.Periodic (fun t => c t 0 - 3) (2 * π) := fun t => by
    show c (t + 2 * π) 0 - 3 = c t 0 - 3
    rw [hper t]
  have hyp : Function.Periodic (fun t => c t 1 - 2) (2 * π) := fun t => by
    show c (t + 2 * π) 1 - 2 = c t 1 - 2
    rw [hper t]
  have hW' : ∀ t, 0 < (fun t => c t 0 - 3) t * deriv (fun t => c t 1 - 2) t -
      (fun t => c t 1 - 2) t * deriv (fun t => c t 0 - 3) t := by
    intro t
    have h1 : deriv (fun t => c t 0 - 3) t = deriv (fun t => c t 0) t := deriv_sub_const _
    have h2 : deriv (fun t => c t 1 - 2) t = deriv (fun t => c t 1) t := deriv_sub_const _
    rw [h1, h2]
    exact hW t
  have hN := Knot.Link.AngularForm.sq_add_sq_pos hW'
  -- the angle
  have hat0 : 0 < arctan (1 / 5 : ℝ) := Real.arctan_pos.2 (by norm_num)
  have hat1 : arctan (1 / 5 : ℝ) < π / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : ℝ → ℝ, Θ = Knot.Link.AngularForm.angle (fun t => c t 0 - 3)
      (fun t => c t 1 - 2) (π - arctan (1 / 5)) := ⟨_, rfl⟩
  have hΘ0 : Θ 0 = π - arctan (1 / 5) := by
    rw [hΘdef]
    exact Knot.Link.AngularForm.angle_zero _ _ _
  have hΘd : ∀ t, HasDerivAt Θ (Knot.Link.AngularForm.angVel (fun t => c t 0 - 3)
      (fun t => c t 1 - 2) t) t := by
    rw [hΘdef]
    exact Knot.Link.AngularForm.hasDerivAt_angle hxs hys hN _
  have hΘs : ContDiff ℝ ∞ Θ := by
    rw [hΘdef]
    exact Knot.Link.AngularForm.contDiff_angle hxs hys hN _
  have hmono : StrictMono Θ := by
    rw [hΘdef]
    exact Knot.Link.AngularForm.strictMono_angle hxs hys hW' _
  have hadv : ∀ t, Θ (t + 2 * π) = Θ t + ∫ s in (0 : ℝ)..2 * π,
      Knot.Link.AngularForm.angVel (fun t => c t 0 - 3) (fun t => c t 1 - 2) s := by
    rw [hΘdef]
    exact Knot.Link.AngularForm.angle_add_two_pi hxs hys hN hxp hyp _
  -- the first corner
  have hx0 : c 0 0 - 3 = -5 / 2 := by
    have h := (hg 0).1.1
    have h' : c 0 0 = 1 / 2 := by simpa using h
    rw [h']
    norm_num
  have hy0 : c 0 1 - 2 = 1 / 2 := by
    have h := (hg 0).1.2.1
    have hX : (trefoilFive.X ((trefoilFive.next ^ (0 : ℤ)) 0) : ℕ) = 2 := by decide
    rw [hX] at h
    have h' : c 0 1 = 2 + 1 / 2 := by simpa using h
    rw [h']
    norm_num
  have hsq : 0 < √(1 + (1 / 5 : ℝ) ^ 2) := by positivity
  have hs0 : sin (Θ 0) = 1 / 5 / √(1 + (1 / 5 : ℝ) ^ 2) := by
    rw [hΘ0, Real.sin_pi_sub, Real.sin_arctan]
  have hc0 : cos (Θ 0) = -(1 / √(1 + (1 / 5 : ℝ) ^ 2)) := by
    rw [hΘ0, Real.cos_pi_sub, Real.cos_arctan]
  have hv0 : Knot.Link.AngularForm.transverse (fun t => c t 0 - 3) (fun t => c t 1 - 2) Θ 0 =
      0 := by
    unfold Knot.Link.AngularForm.transverse
    simp only
    rw [hx0, hy0, hs0, hc0]
    field_simp
    ring
  have hu0 : 0 < Knot.Link.AngularForm.radial (fun t => c t 0 - 3) (fun t => c t 1 - 2) Θ 0 := by
    unfold Knot.Link.AngularForm.radial
    simp only
    rw [hx0, hy0, hs0, hc0]
    have e : (-5 / 2 : ℝ) * -(1 / √(1 + (1 / 5 : ℝ) ^ 2)) +
        1 / 2 * (1 / 5 / √(1 + (1 / 5 : ℝ) ^ 2)) = 13 / 5 / √(1 + (1 / 5 : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e]
    positivity
  have hv := Knot.Link.AngularForm.transverse_eq_zero (hxs.differentiable (by simp))
    (hys.differentiable (by simp)) hN hΘd hv0
  have hu := Knot.Link.AngularForm.radial_pos hxs.continuous hys.continuous hΘs.continuous hN hv
    hu0
  obtain ⟨u, hudef⟩ : ∃ u : ℝ → ℝ, u = Knot.Link.AngularForm.radial (fun t => c t 0 - 3)
      (fun t => c t 1 - 2) Θ := ⟨_, rfl⟩
  rw [← hudef] at hu
  have hxe : ∀ t, c t 0 - 3 = u t * cos (Θ t) := fun t => by
    have h := Knot.Link.AngularForm.x_eq (fun t => c t 0 - 3) (fun t => c t 1 - 2) Θ t
    rw [hv t, zero_mul, sub_zero, ← hudef] at h
    exact h
  have hye : ∀ t, c t 1 - 2 = u t * sin (Θ t) := fun t => by
    have h := Knot.Link.AngularForm.y_eq (fun t => c t 0 - 3) (fun t => c t 1 - 2) Θ t
    rw [hv t, zero_mul, add_zero, ← hudef] at h
    exact h
  -- the ten parts
  have hturn := turn_of_inBox (z := fun t => c t 2) hΘs.continuous hu hxe hye
    (fun k hk t h1 h2 => inBox_of_isNearGridCurve hg hcc hk h1 h2)
    (by rw [hΘ0, abs_lt]; constructor <;> linarith)
  -- the advance over a period
  obtain ⟨-, m, hm⟩ := eq_and_exists_int_of_polar (hu (0 + 2 * π)) (hu 0)
    (by rw [← hxe, ← hxe, hper 0]) (by rw [← hye, ← hye, hper 0])
  have h9 := hturn 9 (by norm_num) (0 + 2 * π) (by push_cast; linarith) (by push_cast; linarith)
  simp only [turnNumber] at h9
  push_cast at h9
  rw [abs_lt] at h9
  have hm2 : m = 2 := by
    have h1 : (1 : ℝ) < m := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith
    have h2 : (m : ℝ) < 3 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith
    have h3 : 1 < m := by exact_mod_cast h1
    have h4 : m < 3 := by exact_mod_cast h2
    omega
  have hΘper : ∀ t, Θ (t + 2 * π) = Θ t + 4 * π := fun t => by
    have h1 := hadv 0
    have h2 := hadv t
    rw [hm2] at hm
    push_cast at hm
    linarith
  have huper : Function.Periodic u (2 * π) := by
    intro t
    rw [hudef]
    unfold Knot.Link.AngularForm.radial
    simp only
    rw [hper t, hΘper t, show Θ t + 4 * π = Θ t + ((2 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨Θ, u, _, hΘs, hΘd, Knot.Link.AngularForm.angVel_pos hW', hΘper,
    by rw [hΘ0]; linarith, by rw [hΘ0]; linarith, hu, hxe, hye, huper, hturn⟩

end Diagram

end Grid
