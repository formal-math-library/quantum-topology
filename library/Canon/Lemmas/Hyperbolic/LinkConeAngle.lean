/-
The cone angles of a deformed hyperbolic structure on a link complement.
-/
import Canon.Hyperbolic.LinkConeVolume

/-!
# The cone angles along a link

A deformed hyperbolic structure on a link complement is completed by the components of the link
whose parameter is not `0`; along a component with parameter `a` the completion has the cone angle
`2π|a|`.

## Main definition

* `Hyperbolic.deformedLinkVolume.angle`.
-/

open Real

noncomputable section

namespace Hyperbolic

variable {N : Type*} [TopologicalSpace N]

open Classical in
/-- The cone angle `2π|a|` at a point of the link. -/
def deformedLinkVolume.angle (L : Set N) (a : ConnectedComponents L → ℝ)
    (y : ↥(deformedLinkVolume.cusps L a)ᶜ) : ℝ :=
  if h : (y : N) ∈ L then 2 * π * |a (ConnectedComponents.mk ⟨y, h⟩)| else 2 * π

end Hyperbolic
