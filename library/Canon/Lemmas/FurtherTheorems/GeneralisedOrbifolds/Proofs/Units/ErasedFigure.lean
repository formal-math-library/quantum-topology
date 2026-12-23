/-
Figures in bordisms without their parts of trivial colour.
-/
import Canon.DGGPR.DecoratedCobordism

/-!
# Figures without their parts of trivial colour

The ribbons of a figure in a bordism whose colour is the unit, and the coupons whose colour is the
identity of the unit, can be left out.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.eraseFigure`: the figure that is left.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.eraseFigure_map`: images.
-/

open CategoryTheory DGGPR MonoidalCategory Set
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- A figure without its ribbons whose colour is the unit and its coupons whose colour is the
identity of the unit. -/
def eraseFigure (T : BordismFigure V X) : BordismFigure V X :=
  ({z ∈ T.1 | z.2.2.2 ≠ 𝟙_ V}, {w ∈ T.2 | w.2 ≠ Arrow.mk (𝟙 (𝟙_ V))})

/-- Erasing the trivial colour commutes with images. -/
theorem eraseFigure_map (j : X → Y) (T : BordismFigure V X) :
    eraseFigure (T.map j) = (eraseFigure T).map j := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, h⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, h⟩
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    exact ⟨w, ⟨hw, h⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h⟩

end FurtherTheorems.GeneralisedOrbifolds

end
