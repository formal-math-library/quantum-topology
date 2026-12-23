import Canon.Bridge.Proofs.BHMV.CupForm

/-!
# The empty extended surface

An extended surface is a closed oriented surface with a Lagrangian subspace of its first real
cohomology.  The type `BordismB.ExtendedSurface` makes cohomology classes of cochains, the type
`Canon.ExtendedSurface` of homomorphisms on first homology.  The two types are in bijection: the
surface stays the same, and the Lagrangian subspace is carried by the evaluation of cocycles on
cycles.  We show that the empty extended surfaces and the disjoint unions correspond.

## Main results

* `Published.Links.ExtendedSurface.equiv`: the two types of extended surfaces are in bijection.
* `Published.Links.ExtendedSurface.equiv_empty`: the empty extended surfaces correspond.
* `Published.Links.ExtendedSurface.equiv_sum`: the disjoint unions correspond.
-/

open AlgebraicTopology

noncomputable section

namespace Published.Links.ExtendedSurface

/-- Extended surfaces `BordismB.ExtendedSurface` are in bijection with extended surfaces
`Canon.ExtendedSurface`. -/
def equiv : BordismB.ExtendedSurface ≃ Canon.ExtendedSurface where
  toFun := BordismB.ExtendedSurface.toOther
  invFun := BordismB.ExtendedSurface.ofOther
  left_inv := BordismB.ExtendedSurface.ofOther_toOther
  right_inv := BordismB.ExtendedSurface.toOther_ofOther

/-- The bijection `equiv` keeps the underlying closed oriented surface. -/
theorem surface_equiv (S : BordismB.ExtendedSurface) :
    (equiv S).surface = BordismB.ClosedOrientedManifold.otherEquiv S.surface :=
  rfl

/-- The bijection `equiv` keeps the Lagrangian subspace: a cohomology class lies in it exactly when
the homomorphism that the class gives on first homology lies in the corresponding subspace. -/
theorem mem_lagrangian_equiv (S : BordismB.ExtendedSurface)
    (c : singularCohomologyB ℝ S.surface.carrier ℝ 1) :
    otherRealCohomologyEquiv S.surface.carrier c ∈ (equiv S).lagrangian ↔ c ∈ S.lagrangian :=
  (otherRealCohomologyEquiv S.surface.carrier).injective.mem_set_image

/-- The empty extended surface `BordismB.ExtendedSurface.empty` is the empty extended surface
`Canon.ExtendedSurface.empty`: the bijection `equiv` carries one to the other. -/
theorem equiv_empty : equiv BordismB.ExtendedSurface.empty = Canon.ExtendedSurface.empty :=
  BordismB.ExtendedSurface.toOther_empty

/-- The disjoint union `BordismB.ExtendedSurface.sum` is the disjoint union
`Canon.ExtendedSurface.disjointUnion`: the bijection `equiv` carries one to the other. -/
theorem equiv_sum (S T : BordismB.ExtendedSurface) :
    equiv (S.sum T) = (equiv S).disjointUnion (equiv T) :=
  BordismB.ExtendedSurface.toOther_sum S T

end Published.Links.ExtendedSurface
