import Canon.Bridge.Proofs.FactorizationHomology.Localisation.OverIso
import Canon.Published2.InfinityCat.FatSliceMap

/-!
# The map of fat slices over a vertex

The localisation of factorization homology uses the map of fat slices over a vertex, defined by the
tautological cocone. It is the official map `Published2.InfinityCat.altSliceOverMap` at the diagram
that consists of this vertex.

## Main results

* `Published2.Links.InfinityCat.overSliceMap_eq`: the two maps are equal.
-/

universe u

open CategoryTheory SSet Simplicial FactorizationHomology.Bridge

namespace Published2.Links.InfinityCat

/-- The map of fat slices over a vertex `x` that the cocone of `x` defines is the composition of
simplices with `F`. -/
theorem overSliceMap_eq {W W' : SSet.{u}} (F : W ⟶ W') (x : W _⦋0⦌) :
    overSliceMap F x = Published2.InfinityCat.altSliceOverMap F (yonedaEquiv_symm_comp x F) :=
  _root_.InfinityCat.altSliceOver.hom_ext_cocone (overSliceMap_cocone F x)

end Published2.Links.InfinityCat
