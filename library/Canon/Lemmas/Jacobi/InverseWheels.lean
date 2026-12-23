/-
The disjoint-union inverse of the wheels element.
-/
import Canon.Lemmas.Jacobi.FullWheels

/-!
# The inverse of the wheels element

`exp (-∑ b_{2n} ω_{2n})`, the inverse of `Ω` for the disjoint union, is strutless, so it gives a
diagrammatic differential operator, the inverse of that of `Ω`.

## Main results

* `Jacobi.FullOpenSpace.component_exp_neg_wheelSeries_mem`: its terms are products of wheels.
* `Jacobi.FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries`: it is strutless.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

/-- Each term of the inverse of the wheels element has as many legs as trivalent vertices. -/
theorem component_exp_neg_wheelSeries_mem (d : ℕ) :
    component (degreePart k) d (GradedCompletion.exp (-wheelSeries k)) ∈ wheelsPart k d :=
  component_exp_mem (-wheelSeries k) (fun m => by
    rw [map_neg, component_wheelSeries]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (wheel_mem_wheelsPart k m))) d

/-- The inverse of the wheels element is strutless. -/
theorem exp_neg_wheelSeries_mem_strutlessSeries :
    GradedCompletion.exp (-wheelSeries k) ∈ strutlessSeries k := fun d =>
  wheelsPart_le_strutlessSpan d (component_exp_neg_wheelSeries_mem k d)

end FullOpenSpace

end Jacobi

end
