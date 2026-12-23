/-
Weighted bounds of the system of a model along a straight knot.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.AxisWeight

/-!
# Weighted bounds

The bound at the weights `(μ, ν)` estimates a test field in `R ^ μ s ^ ν L²`, `s = y / R`, by its
image in `R ^ (μ - 1) s ^ (ν - 1) L²`.

## Main definitions

* `KapustinWitten.KnotEstimate.weightMass`: the square of the weighted norm.
* `KapustinWitten.KnotEstimate.System.HasBound`: the bound.
-/

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F]

/-- The square of the norm in `R ^ μ s ^ ν L²` over the half space, `s = y / R`. -/
def weightMass (μ ν : ℝ) (u : Coord → F) : ℝ≥0∞ :=
  ∫⁻ z in {z | 0 < z 3}, ENNReal.ofReal ((axisWeight (ν - μ) (-ν) z * ‖u z‖) ^ 2)

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The bound of a test field in `R ^ μ s ^ ν L²` by its image. -/
def HasBound (μ ν : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ u : Coord → F, IsTestFour u →
    weightMass μ ν u ≤ C * weightMass (μ - 1) (ν - 1) (S.op u)

/-- The adjoint of the adjoint system is the system. -/
theorem adjointSystem_adjointSystem : S.adjointSystem.adjointSystem = S := by
  cases S
  simp only [adjointSystem, neg_neg]

end KapustinWitten.KnotEstimate.System

end
