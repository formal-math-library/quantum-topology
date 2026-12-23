/-
The surfaces with a Lagrangian of the proofs and the official extended surfaces.
-/
import Canon.Bridge.Proofs.BHMV.CupForm

/-!
# Extended surfaces

The extended surfaces of the weighted bordism category in the proofs, `Canon.ExtendedSurface`, are
the official ones, `BordismB.ExtendedSurface`: a closed oriented surface with a Lagrangian subspace
of its first real cohomology.  The two structures differ in the presentation of orientations, of
cohomology and of the cup product form.

## Main statements

* `Published2.Links.ExtendedSurface.equiv`: the bijection, with `surface_equiv`,
  `lagrangian_equiv`, `equiv_sum` and `equiv_empty`.
-/

open AlgebraicTopology

noncomputable section

namespace Published2.Links.ExtendedSurface

/-- The official extended surfaces are in bijection with those of the proofs.  Corresponding
extended surfaces have the same oriented surface, by `surface_equiv`, and the same Lagrangian, by
`lagrangian_equiv`. -/
def equiv : BordismB.ExtendedSurface ≃ Canon.ExtendedSurface where
  toFun := BordismB.ExtendedSurface.toOther
  invFun := BordismB.ExtendedSurface.ofOther
  left_inv := BordismB.ExtendedSurface.ofOther_toOther
  right_inv := BordismB.ExtendedSurface.toOther_ofOther

/-- The surface of the corresponding extended surface is the same surface, with the same points,
charts and orientation. -/
theorem surface_equiv (S : BordismB.ExtendedSurface) :
    (equiv S).surface = BordismB.ClosedOrientedManifold.otherEquiv S.surface :=
  rfl

/-- The Lagrangian of the corresponding extended surface is the same subspace, read through the
isomorphism of the two forms of the first real cohomology. -/
theorem lagrangian_equiv (S : BordismB.ExtendedSurface) :
    (equiv S).lagrangian =
      S.lagrangian.map (otherRealCohomologyEquiv S.surface.carrier).toLinearMap :=
  rfl

/-- The bijection respects disjoint unions. -/
theorem equiv_sum (S T : BordismB.ExtendedSurface) :
    equiv (S.sum T) = (equiv S).disjointUnion (equiv T) :=
  BordismB.ExtendedSurface.toOther_sum S T

/-- The bijection respects the empty extended surface. -/
theorem equiv_empty : equiv .empty = .empty :=
  BordismB.ExtendedSurface.toOther_empty

end Published2.Links.ExtendedSurface

end
