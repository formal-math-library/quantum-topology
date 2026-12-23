import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.UnderVertex
import Canon.Lemmas.Links2.Proofs.Quasicategory.OverVertex
import Canon.Published2.InfinityCat.SliceOpposite

/-!
# The opposite of the slice under a vertex

The opposite of the slice under a vertex `x` is the slice over `x` in the opposite.  For this the
proofs have the isomorphism `InfinityCat.SliceUnderVertexBridge.iso`; there the slice over `x`
consists of the simplices of one dimension more that end at `x`.  Up to the isomorphism of that
slice with the official one, it is the official isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite AugmentedSimplexCategory SSet

namespace Published2.Links.Quasicategory

/-- **The isomorphisms agree.**  The isomorphism of the proofs from the opposite of the slice under
`x` to the slice over `x` in the opposite, followed by that with the official slice over `x`, is the
official isomorphism. -/
theorem underVertexIso_trans {C : SSet.{u}} (x : C _⦋0⦌) :
    InfinityCat.SliceUnderVertexBridge.iso x ≪≫ overVertexIso (opObjEquiv.symm x : C.op _⦋0⦌) =
      InfinityCat.sliceUnderVertexOpIso x := by
  refine Iso.ext ((Iso.comp_inv_eq _).2
    (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun η ↦ Subtype.ext ?_)))
  refine congrArg (fun σ ↦ OrdinalSum.reverse C (WithInitial.of ⦋0⦌) (WithInitial.of n.unop)
    ((opObjEquiv η).1.app (op (WithInitial.of ⦋0⦌)) σ)) ?_
  exact stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

end Published2.Links.Quasicategory
