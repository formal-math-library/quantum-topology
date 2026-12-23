/-
A stabilisation of the sphere diagram with the stabilising datum.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingCode

/-!
# The two diagrams of the 4-sphere

The diagram with the stabilising datum is a stabilisation of the diagram of genus zero.

* `HandleCalculus.DiagramModels.isStabilisation_stabilisingReversed`.
-/

open Set Surface
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The diagram with the stabilising datum is a stabilisation of the diagram of genus zero. -/
theorem isStabilisation_stabilisingReversed :
    Trisection.IsStabilisation Trisection.SphereDiagram.diagram stabilisingReversed := by
  obtain ⟨U, hU, hne, hd⟩ := exists_isOpen_disjoint_stabilisingCurve
  exact isStabilisation_sphereDiagram isStandardStabilising_stabilisingReversed hU hne
    fun c => disjoint_iUnion_right.2 fun i =>
      (range_curve_stabilisingReversed c i).symm ▸ hd c i

end HandleCalculus.DiagramModels
