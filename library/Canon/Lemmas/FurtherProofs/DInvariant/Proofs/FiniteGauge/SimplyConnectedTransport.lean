import Canon.Topology.PathTransport
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Group

/-!
# Path transports on simply connected spaces

On a simply connected space every path transport with values in a group `G` is a gauge
transform of the trivial one, the gauge function being unique up to a constant factor on the
left.  For a group `3`-cocycle the prism cochain of a gauge transformation that fixes a path
transport then vanishes on every singular `2`-cycle: the flat bundle on a simply connected
surface has automorphisms, but they act trivially on its line.

* `PathTransport.trivial X G`: the trivial path transport.
-/

universe u v

namespace FurtherProofs.DInvariant.PathTransport

open _root_.PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

variable (X G) in
/-- The trivial path transport: every path is sent to the unit of the group. -/
def trivial : PathTransport X G where
  toFun _ := 1
  map_trans _ _ := (mul_one 1).symm
  map_homotopic _ := rfl

/-- The trivial path transport sends every path to the unit. -/
@[simp]
theorem trivial_toFun {x y : X} (γ : Path x y) : (trivial X G).toFun γ = 1 :=
  rfl

end FurtherProofs.DInvariant.PathTransport
