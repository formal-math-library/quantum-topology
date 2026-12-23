/-
Surgery on graph claspers with n nodes: the two definitions agree.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.YModels

/-!
# Surgery of degree `n` on closed oriented three-manifolds

A `Y_n`-surgery is surgery on a connected allowable graph clasper with `n` nodes.  The library has
it twice, over two models of a graph clasper and of its framed link.  `Clasper.IsYSurgery` uses one
star-shaped chart about each leaf and node, in which the components of the framed link are circles
of oscillating height.  `Canon.IsYSurgery` uses boxes about the leaves, the nodes and the edges, in
which they are hairpins.  The closed oriented manifolds are bundled twice as well, and the bijection
`BordismB.ClosedOrientedManifold.otherEquiv` identifies them, with the same points, smooth structure
and orientation.  Under this bijection the two relations are the same.

## Main results

* `Published.Links.YSurgery.isYSurgery_otherEquiv_iff`: the two relations agree.
* `Published.Links.YSurgery.isYSurgery_iff`: the same, read from the other side of the bijection.
-/

namespace Published.Links.YSurgery

open BordismB.ClosedOrientedManifold

variable {n : ℕ}

/-- **The two definitions of a surgery of degree `n` agree.**  For closed oriented three-manifolds
`M` and `N`, the relation `Canon.IsYSurgery` holds between the corresponding manifolds exactly when
`Clasper.IsYSurgery` holds between `M` and `N`: surgery on some connected allowable graph clasper
with `n` nodes in `M` gives `N`. -/
theorem isYSurgery_otherEquiv_iff (M N : BordismB.ClosedOrientedManifold 3) :
    Canon.IsYSurgery n (otherEquiv M) (otherEquiv N) ↔ Clasper.IsYSurgery n M N := by
  obtain ⟨ψ, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
  exact ⟨Clasper.StarModel.isYSurgery hψ, Clasper.ModelBridge.forthModel.isYSurgery⟩

/-- The same agreement from the other side: `Canon.IsYSurgery` is `Clasper.IsYSurgery`, read through
the bijection between the two types of closed oriented manifolds. -/
theorem isYSurgery_iff (M N : Canon.ClosedOrientedManifold 3) :
    Canon.IsYSurgery n M N ↔ Clasper.IsYSurgery n (otherEquiv.symm M) (otherEquiv.symm N) := by
  rw [← isYSurgery_otherEquiv_iff, otherEquiv.apply_symm_apply, otherEquiv.apply_symm_apply]

end Published.Links.YSurgery
