/-
The 3-sphere with a closed diagram.
-/
import Canon.Lemmas.DGGPR.PlainCobordism

/-!
# The 3-sphere with a closed diagram

A ribbon diagram without free ends, carried into the 3-sphere, as a decorated cobordism between
empty surfaces.

## Main definitions

* `FurtherTheory.closedDiagram`: the cobordism.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR

noncomputable section

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The 3-sphere with the closed diagram `D` and the weight `n`. -/
def closedDiagram (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := BordismB.sphere 2
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := D
      nhd := univ
      chart := fun _ => CGP.SphereUnknot.chart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ => CGP.SphereUnknot.contMDiff_chart.contMDiffOn
      injOn_chart := fun _ => CGP.SphereUnknot.injective_chart.injOn
      preservesAt_chart := fun _ p _ => CGP.SphereUnknot.preserves_chart p
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := n

end FurtherTheory

end
