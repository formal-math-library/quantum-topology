import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.MonoidNerve

/-!
# The nerve of a monoid is a monoidal Segal space

The nerve of a monoid, regarded as a 1-uple simplicial space with discrete levels, is a Segal
space with a set of objects that has one element. So it is a monoidal 0-hybrid Segal space with
no further direction: the delooped form of the monoid, seen as a monoidal set.

## Main results

* `HigherCat.discreteSpace.isKMonoidal_nerve_singleObj`: the nerve of a monoid is 1-monoidal.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace discreteSpace

/-- The nerve of a monoid `M`, with discrete levels, is a monoidal 0-hybrid Segal space: its
levels are discrete, and its space of objects is a point. -/
theorem isKMonoidal_nerve_singleObj (M : Type u) [Monoid M] :
    IsKMonoidal 1 0 (discreteSpace.obj (nerve (SingleObj M))) :=
  ⟨⟨isNFoldSegal_ofSimplicial_nerve _, fun _ => discrete_kanComplex _,
      fun i hi => absurd i.2 (by omega), fun j _ => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact SatisfiesSC.of_iso fun k => ⟨_, ⟨ofSimplicialFreezeIso _ k⟩⟩⟩,
    fun _ _ i _ _ => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (isWeakEquivalence_toUnit_discrete_iff _).2
        ⟨(nerveEquiv (C := SingleObj M)).unique⟩⟩

end discreteSpace

end HigherCat
