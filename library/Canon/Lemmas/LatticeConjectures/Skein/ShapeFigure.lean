/-
The points and the figure of the data of a ribbon diagram.
-/
import Canon.RibbonGraph.Family

/-!
# Points and figure of the data of a ribbon diagram

The data of a ribbon diagram have their points and their figure, formed as for a diagram, before
any condition is put on them.

## Main definitions

* `LatticeConjectures.Skein.shapePoints`, `LatticeConjectures.Skein.shapeFigure`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of the data of a diagram: those of the curves and of the squares. -/
def shapePoints (S : Shape C) : Set (ℝ × ℝ × ℝ) :=
  (⋃ r, S.strand r '' Icc 0 1) ∪ ⋃ c, S.plaque c '' unitSquare

/-- The figure of the data of a diagram, formed as for a diagram. -/
def shapeFigure (S : Shape C) : Figure C :=
  ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (S.strand r s, (a * outward (S.graph.dir r)) • deriv (S.strand r) s,
        b • S.framing r s + c • deriv (S.strand r) s, S.colouring.ribbon r)},
    range fun c => (unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)))

/-- A point of a curve is a point of the data. -/
theorem strand_mem_shapePoints {S : Shape C} (r : Fin S.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : S.strand r s ∈ shapePoints S :=
  Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)

/-- A point of a square is a point of the data. -/
theorem plaque_mem_shapePoints {S : Shape C} (c : Fin S.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : S.plaque c q ∈ shapePoints S :=
  Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)

end LatticeConjectures.Skein
