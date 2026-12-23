import Canon.Lemmas.FurtherNotions.CouponTurn.Points
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.RibbonGraph.Skein

/-!
# Figures over a surface without the parameters of their coupons

The parameters of the coupons of a figure can be forgotten before or after a map of the surface
times the line, and before or after an embedding of the cube.

## Main results

* `FurtherNotions.CouponTurn.forgetParameters_mapSpace`,
  `FurtherNotions.CouponTurn.forgetParameters_mapSurface`,
  `FurtherNotions.CouponTurn.forgetParameters_push`: images of figures.
* `FurtherNotions.CouponTurn.exists_figure_eq_mapSpace_of_isIsotopy`: the diagram at the end of an
  isotopy.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

namespace FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The image of a figure without the parameters of its coupons under a map of the surface times
the line. -/
theorem forgetParameters_mapSpace (G : M × ℝ → M × ℝ) (T : SurfaceFigure M C) :
    forgetParameters (T.mapSpace G) = SurfaceFigure.mapSpace G (forgetParameters T) :=
  forgetParameters_image _ _

/-- The image of a figure without the parameters of its coupons under a map of surfaces. -/
theorem forgetParameters_mapSurface {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    (f : M → N) (T : SurfaceFigure M C) :
    forgetParameters (T.map f) = SurfaceFigure.map f (forgetParameters T) :=
  forgetParameters_image _ fun p : M × ℝ => (f p.1, p.2)

/-- The image of a figure without the parameters of its coupons under an embedding of space. -/
theorem forgetParameters_push (ε : ℝ × ℝ × ℝ → M × ℝ) (T : Figure C) :
    forgetParameters (T.push ε) = Figure.push ε (forgetParameters T) :=
  forgetParameters_image _ _

/-- An isotopy of a diagram over a surface ends at a diagram whose figure is the image of the first
figure, and every other diagram at which it ends differs from this one by the parameters of the
coupons. -/
theorem exists_figure_eq_mapSpace_of_isIsotopy [MonoidalCategory C] [RightRigidCategory C]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S S' : SurfaceDiagram U A B} {H : ℝ → M × ℝ → M × ℝ}
    (h : S.IsIsotopy H S') : ∃ E, S.IsIsotopy H E ∧ E.figure = S.figure.mapSpace (H 1) ∧
      forgetParameters E.figure = forgetParameters S'.figure := by
  obtain ⟨-, E, hE⟩ := h.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨E, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, congrArg _ hE⟩, hE,
    (congrArg _ hE).trans h.2.2.2.2.symm⟩

end FurtherNotions.CouponTurn
