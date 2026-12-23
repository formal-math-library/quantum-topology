/-
Weak equivalences of simplicial sets: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Weak equivalences of simplicial sets

`Canon.IsWeakEquivalence f` asks that precomposition with `f` be a bijection of the path components
of the simplicial sets of maps into every Kan complex.  The official `SSet.IsWeakEquivalence f` asks
that it be a bijection of the homotopy classes of maps into every Kan complex.  The homotopy classes
of maps are these path components, so the two notions agree.

## Main results

* `Published2.Links.SimplicialSet.isWeakEquivalence_iff`: the same maps are weak equivalences.
-/

universe u

open CategoryTheory

namespace Published2.Links.SimplicialSet

/-- A map of simplicial sets is a weak equivalence in the sense of the proofs if and only if it is
one in the official sense, for every map. -/
theorem isWeakEquivalence_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    Canon.IsWeakEquivalence f ↔ SSet.IsWeakEquivalence f :=
  (HigherCat.Bridge.isWeakEquivalence_iff f).trans (SSet.Ulift.isWeakEquivalence_iff_higherCat f).symm

end Published2.Links.SimplicialSet
