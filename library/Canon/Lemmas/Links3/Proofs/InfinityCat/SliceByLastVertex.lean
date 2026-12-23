import Canon.Bridge.Proofs.Export.Higher.SliceOverVertex
import Canon.Published3.InfinityCat.SliceSimplices

/-!
# The slice over a vertex and its simplices

Some proofs describe the slice over a vertex `x` of a simplicial set, which is defined by joins, by
the simplices with last vertex `x`. Their isomorphism is the official one: the two simplicial sets
of simplices with last vertex `x` have the same simplices.

## Main definition

* `Published3.Links.SliceByLastVertex.simplicesOverIso x`: the two simplicial sets of simplices with
  last vertex `x` are the same.

## Main result

* `Published3.Links.SliceByLastVertex.sliceToSimplices_comp`: so are the isomorphisms.
-/

open CategoryTheory Simplicial Opposite AugmentedSimplexCategory

universe u

namespace Published3.Links.SliceByLastVertex

open Export.SliceOverVertexBridge

variable {C : SSet.{u}} (x : C _⦋0⦌)

/-- The official simplicial set of the simplices with last vertex `x` is that of the proofs: the
isomorphism takes every simplex of `C` to itself. -/
def simplicesOverIso : simplicesOver x ≅ SSet.overVertex x :=
  NatIso.ofComponents (fun n => Equiv.toIso (Equiv.subtypeEquivRight fun σ => by
    rw [inr_point]))
    fun {n m} θ => by
      have h : tensorHomOf θ.unop (𝟙 ⦋0⦌) = SSet.overVertex.extendLast θ.unop :=
        whiskerRight_point θ.unop
      refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
      exact congrArg (fun f : ⦋m.unop.len + 1⦌ ⟶ ⦋n.unop.len + 1⦌ => C.map f.op σ.1) h

/-- **The description of the slice by simplices.** The isomorphism of the proofs from the slice over
`x` to the simplices with last vertex `x` is the official one. -/
theorem sliceToSimplices_comp : sliceToSimplices x ≫ (simplicesOverIso x).hom = (iso x).hom :=
  rfl

end Published3.Links.SliceByLastVertex
