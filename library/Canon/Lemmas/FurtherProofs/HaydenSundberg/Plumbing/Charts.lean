/-
Coordinates of space in which a band of the plumbing model lies over the boundary of a square.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Tubes

/-!
# Coordinates about the two bands

Each band of the model runs across the boundary of a rectangle.  In suitable coordinates the
rectangle is the unit square, the band lies over its boundary, and the first coordinate is the place
across the band.

## Main definitions

* `FurtherProofs.HaydenSundberg.Plumbing.firstChart`,
  `FurtherProofs.HaydenSundberg.Plumbing.secondChart`: the coordinates.

## Main results

* `FurtherProofs.HaydenSundberg.Plumbing.firstDepth_firstChart`,
  `FurtherProofs.HaydenSundberg.Plumbing.secondDepth_secondChart`: the depths are positive over
  the inside of the square and vanish over its boundary.
-/

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The coordinates about the first band. -/
def firstChart : ℝ × ℝ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (turn (3 / 2 + 3 / 2 * q.2.2) * ⟨2 * q.2.1, q.1⟩, 3 / 2 + 3 / 2 * q.2.2)
  invFun p := ((firstCoord p).im, (firstCoord p).re / 2, (p.2 - 3 / 2) / (3 / 2))
  left_inv q := by
    simp only [firstCoord_turn_mul]
    ext <;> simp
  right_inv p := by
    have h1 : 3 / 2 + 3 / 2 * ((p.2 - 3 / 2) / (3 / 2)) = p.2 := by ring
    simp only [h1, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), Complex.eta, turn_mul_firstCoord]
  continuous_toFun := by
    have h : Continuous fun q : ℝ × ℝ × ℝ => (⟨2 * q.2.1, q.1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun q : ℝ × ℝ × ℝ => (2 * q.2.1, q.1)) (by fun_prop)
    fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates about the second band. -/
def secondChart : ℝ × ℝ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (⟨q.1, 4 * q.2.1⟩, 1 + q.2.2)
  invFun p := (p.1.re, p.1.im / 4, p.2 - 1)
  left_inv q := by ext <;> simp
  right_inv p := by
    simp only [mul_div_cancel₀ _ (four_ne_zero (α := ℝ)), Complex.eta, add_sub_cancel]
  continuous_toFun := by
    have h : Continuous fun q : ℝ × ℝ × ℝ => (⟨q.1, 4 * q.2.1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun q : ℝ × ℝ × ℝ => (q.1, 4 * q.2.1)) (by fun_prop)
    fun_prop
  continuous_invFun := by fun_prop

/-- The sign of the smaller one of two depths. -/
private theorem min_sign {c k r : ℝ} (hc : 0 < c) (hk : 0 < k) (hr : 0 < r) (x : ℝ × ℝ) :
    (0 < min (min (c * (1 - x.2 ^ 2)) r) (k * (1 - |x.1|)) ↔ ‖x‖ < 1) ∧
      (0 ≤ min (min (c * (1 - x.2 ^ 2)) r) (k * (1 - |x.1|)) ↔ ‖x‖ ≤ 1) := by
  constructor
  · rw [lt_min_iff, lt_min_iff, and_iff_left hr, mul_pos_iff_of_pos_left hc,
      mul_pos_iff_of_pos_left hk, sub_pos, sub_pos, sq_lt_one_iff_abs_lt_one, and_comm]
    exact max_lt_iff.symm
  · rw [le_min_iff, le_min_iff, and_iff_left hr.le, mul_nonneg_iff_of_pos_left hc,
      mul_nonneg_iff_of_pos_left hk, sub_nonneg, sub_nonneg, sq_le_one_iff_abs_le_one, and_comm]
    exact max_le_iff.symm

private theorem eq_zero_iff_of_sign {f n : ℝ} (h : (0 < f ↔ n < 1) ∧ (0 ≤ f ↔ n ≤ 1)) :
    f = 0 ↔ n = 1 :=
  ⟨fun h0 => le_antisymm (h.2.1 h0.ge) (not_lt.1 fun h1 => (h.1.2 h1).ne' h0),
    fun h0 => le_antisymm (not_lt.1 fun h1 => (h.1.1 h1).ne h0) (h.2.2 h0.le)⟩

/-- The first rectangle is the unit square in its coordinates. -/
theorem firstDepth_firstChart (q : ℝ × ℝ × ℝ) :
    (0 < firstDepth (firstChart q) ↔ ‖q.2‖ < 1) ∧ (0 ≤ firstDepth (firstChart q) ↔ ‖q.2‖ ≤ 1) := by
  have h : firstDepth (firstChart q) = min (min (9 / 4 * (1 - q.2.2 ^ 2)) (3 / 4))
      (2 * (1 - |q.2.1|)) := by
    refine (firstDepth_turn_mul _ _).trans ?_
    show min (min _ (3 / 4)) (2 - |2 * q.2.1|) = _
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_one_sub 2 |q.2.1|]
    congr 2
    ring
  rw [h]
  exact min_sign (by norm_num) two_pos (by norm_num) q.2

/-- The boundary of the first rectangle is that of the square. -/
theorem firstDepth_eq_zero_iff {q : ℝ × ℝ × ℝ} : firstDepth (firstChart q) = 0 ↔ ‖q.2‖ = 1 :=
  eq_zero_iff_of_sign (firstDepth_firstChart q)

/-- The second rectangle is the unit square in its coordinates. -/
theorem secondDepth_secondChart (q : ℝ × ℝ × ℝ) :
    (0 < secondDepth (secondChart q) ↔ ‖q.2‖ < 1) ∧
      (0 ≤ secondDepth (secondChart q) ↔ ‖q.2‖ ≤ 1) := by
  have h : secondDepth (secondChart q) = min (min (1 * (1 - q.2.2 ^ 2)) 1)
      (4 * (1 - |q.2.1|)) := by
    rw [min_eq_left (a := 1 * (1 - q.2.2 ^ 2)) (by nlinarith [sq_nonneg q.2.2])]
    show min ((1 + q.2.2) * (2 - (1 + q.2.2))) (4 - |4 * q.2.1|) = _
    rw [abs_mul, abs_of_pos (four_pos : (0 : ℝ) < 4), mul_one_sub 4 |q.2.1|]
    congr 1
    ring
  rw [h]
  exact min_sign one_pos four_pos one_pos q.2

/-- The boundary of the second rectangle is that of the square. -/
theorem secondDepth_eq_zero_iff {q : ℝ × ℝ × ℝ} : secondDepth (secondChart q) = 0 ↔ ‖q.2‖ = 1 :=
  eq_zero_iff_of_sign (secondDepth_secondChart q)

end FurtherProofs.HaydenSundberg.Plumbing
