import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.StrictDiagrams
import Canon.Lemmas.Links3.Proofs.CobordismGeneral.CoherentFunctor
import Canon.Published3.HomotopyCoherent.OfFunctor

/-!
# Strict diagrams as homotopy coherent diagrams

A functor to the diagrams of simplicial sets on a category `I` gives a coherent functor of the
proofs. It is the official homotopy coherent diagram of this functor, when diagrams of simplicial
sets are read as simplicial objects in the functors from `I` to sets.

## Main results

* `Published3.Links.CoherentFunctor.equiv_ofFunctor`: the two constructions agree.
-/

open CategoryTheory SimplicialCategory

universe u v

namespace Published3.Links.CoherentFunctor

variable {P : Type u} [Category.{v} P] {I : Type} [Category.{0} I]

/-- **The coherent functor of a functor** is the official homotopy coherent diagram of this
functor. -/
theorem equiv_ofFunctor (V : P ⥤ I ⥤ SSet.{0}) :
    equiv (CobordismGeneral.CoherentLimits.CoherentFunctor.ofFunctor V) =
      Published3.CoherentFunctor.ofFunctor (V ⋙ flipFunctor I SimplexCategoryᵒᵖ Type) := by
  refine (Published3.CoherentFunctor.mk.injEq _ _ _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq ?_⟩
  funext n σ i j
  exact hom_ext fun q x q' φ d a => rfl

end Published3.Links.CoherentFunctor
