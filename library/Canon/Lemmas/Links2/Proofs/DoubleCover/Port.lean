/-
The mod 2 cocycles of the library `Port` are the official ones.
-/
import Canon.Lemmas.Links2.Proofs.DoubleCover.Cocycle
import Canon.Lemmas.Port.Manifold.PL.DoubleCover

/-!
# Mod 2 cocycles of the library `Port`

`Port.IsEdgeCocycle` is the same notion as `Canon.IsEdgeCocycle`, so its cocycles are the official
1-cocycles with values in the group of order two.

## Main results

* `Published2.Links.DoubleCover.isEdgeCocycle_iff_port`
-/

open Geometry Multiplicative

namespace Published2.Links.DoubleCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {c : E → E → ZMod 2}

open Classical in
/-- For every complex `K` in a vector space, a function `c` of two points is a cocycle in the sense
of `Port.IsEdgeCocycle` exactly when it agrees on the edges and at the vertices of `K` with an
official 1-cocycle with values in the group of order two, and then with only one. -/
theorem isEdgeCocycle_iff_port : Port.IsEdgeCocycle K c ↔
    ∃! g : SimplicialCocycle (Checks.GluedSimplices.ofGeometric K) (Multiplicative (ZMod 2)),
      ∀ x y, {x, y} ∈ Checks.GluedSimplices.ofGeometric K → g x y = ofAdd (c x y) :=
  isEdgeCocycle_iff

end Published2.Links.DoubleCover
