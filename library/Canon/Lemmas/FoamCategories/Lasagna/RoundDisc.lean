/-
Round discs in the plane.
-/
import Mathlib.Analysis.Convex.Strict
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Round discs

The discs in which local moves of drawn diagrams are made.

* `FoamCat.roundDisc c R`: the closed round disc in the product plane.
* `FoamCat.strictConvex_roundDisc`, `FoamCat.isCompact_roundDisc`: its properties.
-/

namespace FoamCat

/-- The closed round disc of radius `R` about `c`. -/
def roundDisc (c : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {x | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ R ^ 2}

/-- A round disc is compact. -/
theorem isCompact_roundDisc (c : ℝ × ℝ) (R : ℝ) : IsCompact (roundDisc c R) := by
  refine (isCompact_closedBall c |R|).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  have hx' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ R ^ 2 := hx
  exact ⟨sq_le_sq.1 (by nlinarith), sq_le_sq.1 ((le_add_of_nonneg_left (sq_nonneg _)).trans hx')⟩

/-- A point nearer to the centre than the radius is an interior point. -/
theorem lt_mem_interior {c : ℝ × ℝ} {R : ℝ} {x : ℝ × ℝ}
    (hx : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < R ^ 2) : x ∈ interior (roundDisc c R) :=
  interior_maximal (t := {y : ℝ × ℝ | (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2 < R ^ 2})
    (fun _ hy => le_of_lt hy) (isOpen_lt (by fun_prop) continuous_const) hx

/-- A round disc is strictly convex. -/
theorem strictConvex_roundDisc (c : ℝ × ℝ) (R : ℝ) : StrictConvex ℝ (roundDisc c R) := by
  intro x hx y hy hxy a b ha hb hab
  refine lt_mem_interior ?_
  have hx' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ R ^ 2 := hx
  have hy' : (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2 ≤ R ^ 2 := hy
  have hd : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    rcases not_and_or.1 (fun h => hxy (Prod.ext h.1 h.2)) with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.2 h))
  obtain rfl : b = 1 - a := eq_sub_iff_add_eq'.2 hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx' ha.le, mul_le_mul_of_nonneg_left hy' hb.le,
    mul_pos (mul_pos ha hb) hd]

end FoamCat
