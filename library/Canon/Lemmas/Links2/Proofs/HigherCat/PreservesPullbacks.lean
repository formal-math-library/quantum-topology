import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Published2.HomotopyPullback.Preserving

/-!
# Functors that preserve homotopy pullback squares

The proofs ask of an endofunctor of the n-uple simplicial spaces that it keeps the commuting squares
of diagrams of Kan complexes that are homotopy cartesian at every level. This is the official
condition on a functor between diagrams of spaces, in which the squares commute as homotopy pullback
squares do.

## Main results

* `Published2.Links.HigherCat.preservesHomotopyCartesian_iff`: the two conditions agree.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.HigherCat

/-- **The two conditions agree** for every endofunctor of the n-uple simplicial spaces: it keeps
homotopy cartesian squares in the proofs exactly when it preserves homotopy pullback squares in the
official sense. -/
theorem preservesHomotopyCartesian_iff {n : ℕ}
    (F : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n) :
    Bridge.PreservesHomotopyCartesian F ↔ PreservesHomotopyPullbacks F :=
  ⟨fun h _ _ _ _ _ _ _ _ hW hX hY hZ hs =>
      h (NatTrans.ext (funext fun k => (hs k).1)) hW hX hY hZ hs,
    fun h _ _ _ _ p q f g _ => h p q f g⟩

end Published2.Links.HigherCat
