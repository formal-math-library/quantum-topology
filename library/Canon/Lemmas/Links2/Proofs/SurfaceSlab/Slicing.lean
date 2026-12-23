/-
The pieces of ribbon graphs over a surface between two horizontal levels.
-/
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Slab
import Canon.Published2.SurfaceSlab

/-!
# The slab of a ribbon graph over a surface

Between two straight levels a ribbon graph over a surface has the slab
`RibbonGraphB.SurfaceDiagram.slab`.  It is a slab in the sense of `Published2.SurfaceSlab.IsSlab`,
and the only one up to the choice of numberings and parametrisations, which a figure does not
record.

## Main results

* `Published2.Links.SurfaceSlab.isSlab_slab`
* `Published2.Links.SurfaceSlab.isSlab_iff`
-/

open CategoryTheory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

namespace Published2.Links.SurfaceSlab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S : SurfaceDiagram U A B} {a b : ℝ}

/-- **Slabs are unique.** The slabs of a ribbon graph between two straight levels are the ribbon
graphs with the figure of its slab `RibbonGraphB.SurfaceDiagram.slab`. -/
theorem isSlab_iff (h : S.IsSlab a b) {E : SurfaceDiagram U A' B'} :
    Published2.SurfaceSlab.IsSlab S a b E ↔ E.figure = (S.slab h).figure := by
  rw [SurfaceDiagram.figure_slab, univ_prod]
  exact ⟨fun e => e.2.2.2, fun e => ⟨h.nonneg, h.lt, h.le_one, e⟩⟩

/-- **The slab is a slab.** The ribbon graph with the underlying graph
`RibbonGraphB.SurfaceDiagram.slabGraph` and the colouring
`RibbonGraphB.SurfaceDiagram.slabColouring` is a slab. -/
theorem isSlab_slab (h : S.IsSlab a b) : Published2.SurfaceSlab.IsSlab S a b (S.slab h) :=
  (isSlab_iff h).2 rfl

end Published2.Links.SurfaceSlab
