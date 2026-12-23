/-
Triviality of higher homotopy groups: criteria, vector spaces, products, covering maps.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting

/-!
# Triviality of homotopy groups

Criteria for the homotopy groups `HomotopyGroup N X x` of Mathlib (`π_n X x` for `N = Fin n`)
to be trivial.  These groups are built from maps of the cube `N → I` that are constant on its
boundary `Cube.boundary N`, so the file starts with the point-set facts about the cube that the
lifting of such maps through a covering map needs.

## Main results

* `GenLoop.map`, `GenLoop.Homotopic.map`: the image of a generalized loop under a continuous map.
-/

open scoped unitInterval Topology Topology.Homotopy

namespace FurtherProofs.RationalSurgery.Cube

variable (N : Type*)

variable {N}

/-- The zero vertex lies on the boundary of a cube of positive dimension. -/
theorem zero_mem_boundary [Nonempty N] : (fun _ => 0 : N → I) ∈ Cube.boundary N :=
  ⟨Classical.arbitrary N, Or.inl rfl⟩

end FurtherProofs.RationalSurgery.Cube

variable {N : Type*} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace FurtherProofs.RationalSurgery.GenLoop

/-- The image of a generalized loop under a continuous map. -/
def map (f : C(X, Y)) {x : X} (g : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp g.1, fun y hy => by simp [g.2 y hy]⟩

end FurtherProofs.RationalSurgery.GenLoop
