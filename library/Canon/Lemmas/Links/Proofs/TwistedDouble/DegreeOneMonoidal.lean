import Canon.Lemmas.Links.Proofs.TwistedDouble.DegreeOneRep

/-!
# The monoidal structure on central objects of degree one, in two versions

The functor that takes an object of degree `1` of the Drinfeld centre of `Vec_G^ω` as a
representation of `G` is monoidal. The structures `TensorCat.VecG.centerRepFunctorCore` and
`Published.TwistedDouble.degreeOneMonoidal` consist of the same linear maps: a tensor product
`v ⊗ w` goes to the family of the products `v i * w j`, and a scalar to the row with this one entry.

## Main results

* `Published.Links.DegreeOneMonoidal.centerRepFunctorCore_hom`: the equality of the two structures.
-/

universe u v v'

open CategoryTheory TensorCat groupCohomology

namespace Published.Links.DegreeOneMonoidal

open Published.TwistedDouble

/-- **The monoidal structure on central objects of degree one.** For every isomorphism `e : G' ≃* G`
the monoidal structure `TensorCat.VecG.centerRepFunctorCore e` is
`Published.TwistedDouble.degreeOneMonoidal ω`: the comparison of the unit objects is the same linear
map in both, and so is the comparison of the tensor products for any two objects of degree one. By
`Published.Links.DegreeOneRep.centerRepFunctor_eq` the two functors are equal, up to the restriction
of representations along `e`, which changes neither spaces nor linear maps. -/
theorem centerRepFunctorCore_hom {k : Type u} [Field k] {G : Type v} [Group G]
    {ω : mulCocycles₃ G kˣ} {G' : Type v'} [Group G'] (e : G' ≃* G) :
    (VecG.centerRepFunctorCore (k := k) (ω := ω) e).εIso.hom.hom =
        (degreeOneMonoidal ω).εIso.hom.hom ∧
      ∀ X Y : (degreeOne ω).FullSubcategory,
        ((VecG.centerRepFunctorCore e).μIso X Y).hom.hom =
          ((degreeOneMonoidal ω).μIso X Y).hom.hom :=
  ⟨rfl, fun _ _ => rfl⟩

end Published.Links.DegreeOneMonoidal
