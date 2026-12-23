/-
Two intervals glued at a point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.Manifold.Integral.Segment
import Canon.Lemmas.QuantisationTheory.BVBFV.CutInterval

/-!
# Two intervals glued at a point

The interval is glued from its two halves.  The order of the points of the halves and the values of
their propagators are given in formulas.

## Main definitions

* `QuantisationTheory.CutInterval.cutConstants`: the first half has two `B`-ends, the second two
  `A`-ends.

## Main results

* `QuantisationTheory.CutInterval.exists_half`: every point but the middle lies on a half, off the
  seam.
-/

open Set
open scoped Manifold ContDiff
open Manifold BVBFV IntervalModel

set_option maxSynthPendingDepth 3

noncomputable section

/-- The integral over the point with positive sign is the value. -/
theorem Manifold.integral_euclidean_zero
    (α : (x : EuclideanSpace ℝ (Fin 0)) → TangentSpace (𝓡 0) x [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) (Orientation.euclidean 0) α = α 0 ![] := by
  have : Fintype (EuclideanSpace ℝ (Fin 0)) := Fintype.ofSubsingleton 0
  rw [integral_eq_sum_of_zero_dim, Fintype.sum_subsingleton _ 0]
  exact ((congrArg (· * _) (frameSign_euclidean_zero 0 _).1).trans (one_mul _)).trans
    (congrArg (α 0) (Subsingleton.elim _ _))

namespace QuantisationTheory.CutInterval

variable {s₁ s₂ : Set Ends} (h₁ : Sum.inr 0 ∉ s₁) (h₂ : Sum.inl 0 ∈ s₂)

/-- Points of the first interval other than its right end are off the seam. -/
theorem lower_notMem_seam {x : unitInterval} (hx : x ≠ 1) :
    (cutBetween s₁ s₂ h₁ h₂).fold (Sum.inl x) ∉ range (cutBetween s₁ s₂ h₁ h₂).seam :=
  fun ⟨_, h⟩ => hx (injective_lower (h.symm.trans lower_one.symm))

/-- Points of the second interval other than its left end are off the seam. -/
theorem upper_notMem_seam {x : unitInterval} (hx : x ≠ 0) :
    (cutBetween s₁ s₂ h₁ h₂).fold (Sum.inr x) ∉ range (cutBetween s₁ s₂ h₁ h₂).seam :=
  fun ⟨_, h⟩ => hx (injective_upper (h.symm.trans upper_zero.symm))

/-- An interval with two `B`-ends glued to one with two `A`-ends. -/
abbrev cutConstants :
    BoundaryGluing (interval (∅ : Set Ends)) (interval univ) (interval (gluedPart ∅ univ)) :=
  cutBetween ∅ univ (notMem_empty _) (mem_univ _)

/-- The values of the propagator of an interval with two `B`-ends. -/
theorem gauge_apply (x y : unitInterval) :
    IntervalModel.gauge.propagator (x, y) ![] = (y : ℝ) - if y < x then 0 else 1 :=
  rfl

/-- The values of the propagator of an interval with two `A`-ends. -/
theorem gaugeA_apply (x y : unitInterval) :
    IntervalPropagator.gaugeA.propagator (x, y) ![] = (if y < x then 1 else 0) - x := by
  refine (show _ = (if y < x then (1 : ℝ) else 0) + (-1 * x + 0 * y + 0) from rfl).trans ?_
  ring

/-- The values of the kernels. -/
theorem kernel_apply (s : Set Ends) (a b c : ℝ) (x y : unitInterval) :
    IntervalPropagator.kernel s a b c (x, y) ![] = (if y < x then 1 else 0) + (a * x + b * y + c) :=
  rfl

/-- Every point but the middle lies on one of the halves, off the seam. -/
theorem exists_half {z : unitInterval} (hz : z ≠ middle) :
    (∃ x : unitInterval, x ≠ 1 ∧ lower x = z) ∨ ∃ x : unitInterval, x ≠ 0 ∧ upper x = z := by
  obtain ⟨x | x, rfl⟩ := isCutAlong_halves.2.2.2.2.2.1.2.2.1 z
  · exact Or.inl ⟨x, fun h => hz ((congrArg lower h).trans lower_one), rfl⟩
  · exact Or.inr ⟨x, fun h => hz ((congrArg upper h).trans upper_zero), rfl⟩

/-- The order of two points of the first interval. -/
theorem lower_lt_lower_iff {x y : unitInterval} : lower x < lower y ↔ x < y := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, coe_lower, coe_lower]
  constructor <;> intro h <;> linarith

/-- The order of two points of the second interval. -/
theorem upper_lt_upper_iff {x y : unitInterval} : upper x < upper y ↔ x < y := by
  rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, coe_upper, coe_upper]
  constructor <;> intro h <;> linarith

/-- Points of the first interval come before those of the second. -/
theorem lower_le_upper (x y : unitInterval) : lower x ≤ upper y := by
  rw [← Subtype.coe_le_coe, coe_lower, coe_upper]
  linarith [x.2.2, y.2.1]

/-- Points of the first interval but its right end come strictly before those of the second. -/
theorem lower_lt_upper {x : unitInterval} (hx : x ≠ 1) (y : unitInterval) : lower x < upper y := by
  have hx' : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h => hx (Subtype.ext h)
  rw [← Subtype.coe_lt_coe, coe_lower, coe_upper]
  linarith [y.2.1]

end QuantisationTheory.CutInterval
