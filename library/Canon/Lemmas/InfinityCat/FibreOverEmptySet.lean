import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The objects over the set without points

For a symmetric monoidal infinity-category the fibre over `⟨0⟩` is the product of no copies of the
fibre over `⟨1⟩`, so all of its morphisms are invertible.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isInvertibleEdge_fibre_zero`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- All morphisms of the fibre of a symmetric monoidal infinity-category over `⟨0⟩` are
invertible. -/
theorem IsSymmetricMonoidal.isInvertibleEdge_fibre_zero {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) {x y : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge e := by
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NFin.pt 0)
  obtain ⟨F, -, hF⟩ := hq.segal 0
  have := hF.2.1
  refine hF.isInvertibleEdge_of_map e (isInvertibleEdge_of_edge_eq
    (f := Edge.id ((Limits.Pi.lift F).app _ x)) ?_ (isInvertibleEdge_id _))
  exact SSet.yonedaEquiv.symm.injective (Limits.Pi.hom_ext _ _ fun k => k.elim0)

end InfinityCat
