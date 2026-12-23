/-
The slice of a simplicial set over a vertex: the model of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Export.Higher.SliceOverVertex
import Canon.Export.Higher.SliceForget

/-!
# The slice over a vertex

The simplices of `SSet.overVertex x` are the simplices of one dimension more that end at `x`.  Those
of the official `SSet.sliceOverVertex x` are the maps from a join with the point that send the point
to `x`.  A simplex of one dimension more is a map from such a join, so the two simplicial sets are
isomorphic; the isomorphism respects the projections to the simplicial set in which `x` lies.

## Main results

* `Published2.Links.Quasicategory.overVertexIso`: the isomorphism.
* `Published2.Links.Quasicategory.overVertexIso_hom_forget`: it is one over the simplicial set.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published2.Links.Quasicategory

variable {X : SSet.{u}}

/-- The slice over a vertex of the proofs is isomorphic to the official one, for every vertex of
every simplicial set. -/
noncomputable def overVertexIso (x : X _⦋0⦌) : SSet.overVertex x ≅ SSet.sliceOverVertex x :=
  (Export.SliceOverVertexBridge.iso x).symm

/-- The isomorphism of the two slices over a vertex respects their projections to the simplicial
set. -/
theorem overVertexIso_hom_forget (x : X _⦋0⦌) :
    (overVertexIso x).hom ≫ Export.sliceOverVertexForget x = SSet.overVertex.forget x := by
  refine (Iso.inv_comp_eq _).2
    (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun η ↦ ?_))
  refine Eq.trans ?_ (Export.SliceOverVertexBridge.app_star_eq x η
    (Limits.Types.terminalIso.inv PUnit.unit))
  exact Functor.map_id_apply (Export.SliceOverVertexBridge.aug X) (op (WithInitial.of n.unop)) _

end Published2.Links.Quasicategory
