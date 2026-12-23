/-
Arrows between the images of objects, in the two parts of the library.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Fibre
import Canon.Published2.HigherCat.ArrowEnds

/-!
# Arrows between the images of objects

For a map `φ` of iterated simplicial spaces the proofs compare the arrows of the source with the
homotopy pullback of the arrows of the target along the map of pairs of objects.  All three parts of
this comparison are the official ones.

## Main results

* `Published2.Links.ArrowEnds.endpoints_eq`: the source and the target of arrows.
* `Published2.Links.ArrowEnds.pullbackHomTarget_eq`: the homotopy pullback.
* `Published2.Links.ArrowEnds.pullbackHom_eq`: the comparison map.
-/

universe u

open HigherCat

namespace Published2.Links.ArrowEnds

variable {n : ℕ} {A B : NUpleSimplicialSpace.{u} (n + 1)}

/-- The maps that take an arrow to its source and its target agree. -/
theorem endpoints_eq : Bridge.endpoints A = Published2.ArrowEnds.endpoints A := rfl

/-- The spaces of arrows between the images of objects agree. -/
theorem pullbackHomTarget_eq (φ : A ⟶ B) :
    Bridge.pullbackHomTarget φ = Published2.ArrowEnds.betweenImages φ := rfl

/-- The comparison maps from the arrows of the source to these spaces agree. -/
theorem pullbackHom_eq (φ : A ⟶ B) :
    Bridge.pullbackHom φ = Published2.ArrowEnds.toBetweenImages φ := rfl

end Published2.Links.ArrowEnds
