/-
Ribbon graphs drawn by expressions in a coordinate cube.
-/
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.Published2.ColouredRibbonGraph.Presented

/-!
# Ribbon graphs drawn by expressions in a coordinate cube

In the proofs a closed expression in elementary ribbon graphs draws a ribbon graph in an oriented
coordinate cube of a 3-manifold. Every such expression has the figure of some ribbon diagram, and
the graph is the one that this diagram presents in the official sense.

## Main results

* `Published2.Links.RibbonGraph.cubeGraph_eq_presentedIn`
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

namespace Published2.Links.RibbonGraph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}

/-- **The graph that a closed expression draws in an oriented coordinate cube.**  There are ribbon
diagrams with the figure of the expression, and the graph is the one that each of them presents. -/
theorem cubeGraph_eq_presentedIn (hβ : IsOrientedCube o β)
    (D : RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (∃ Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty, Λ.figure = D.figure) ∧
      ∀ Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty, Λ.figure = D.figure →
        RibbonSkein.cubeGraph hβ D = ColouredRibbonGraph.presentedIn hβ Λ :=
  ⟨D.isDrawn, fun _ h =>
    InManifold.ext_figure ((RibbonSkein.figure_cubeGraph hβ D).trans (congrArg _ h.symm))⟩

end Published2.Links.RibbonGraph
