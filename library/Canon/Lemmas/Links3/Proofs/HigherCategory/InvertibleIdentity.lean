/-
The map from the objects of a Segal space to its invertible arrows.
-/
import Canon.Lemmas.Links3.Proofs.HigherCat.Completion
import Canon.Published2.SegalSpace.InvertibleArrows

/-!
# From objects to invertible arrows

The proofs write the space of invertible arrows of a simplicial space as a union of components of
the space of arrows.  For Kan complexes it is the official space of invertible arrows, and the two
maps that send an object to its identity arrow correspond.

## Main result

* `Published3.Links.InvertibleIdentity.toInvertibleEdges_comp_eqToIso`: the comparison.
-/

universe u

open CategoryTheory Simplicial

namespace Published3.Links.InvertibleIdentity

/-- The map of the proofs from objects to invertible arrows is the official one. -/
theorem toInvertibleEdges_comp_eqToIso {X : SimplicialObject SSet.{u}}
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) :
    Canon.SimplicialSpace.toInvertibleEdges X ≫
        (SSet.Subcomplex.eqToIso (Completion.invertibleEdges_eq_invSpace hX)).hom =
      Published2.identityArrows.app X :=
  rfl

end Published3.Links.InvertibleIdentity
