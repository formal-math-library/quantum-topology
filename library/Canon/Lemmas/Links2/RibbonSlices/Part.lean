import Canon.RibbonGraph.Diagram

/-!
# The part of a ribbon graph in a region

## Main definitions

* `Published2.RibbonSlices.part T R`: the part of the figure `T` that lies in the region `R`.
-/

open CategoryTheory RibbonGraphB

universe v u

namespace Published2.RibbonSlices

variable {C : Type u} [Category.{v} C]

/-- The part of a ribbon graph in a region `R` of space: the points of its ribbons in `R` and the
coupons that meet `R`. -/
def part (T : Figure C) (R : Set (ℝ × ℝ × ℝ)) : Figure C :=
  ({z ∈ T.1 | z.1 ∈ R}, {κ ∈ T.2 | ∃ q, κ.1 q ∈ R})

end Published2.RibbonSlices
