import Canon.Lemmas.FurtherNotions.FormalSums.Manifolds
import Canon.Lemmas.FurtherNotions.SpacesContinuity
import Canon.Lemmas.FurtherNotions.SpacesExcision

/-!
# Ordinary homology is a homology theory for manifolds

The functor that sends a manifold to the formal sums of its singular simplices satisfies ⊗-excision
and is continuous.

## Main results

* `FurtherNotions.FormalSums.isExcisive_chains`, `FurtherNotions.FormalSums.isContinuous_chains`
-/

open CategoryTheory SimplicialCategory Topology

noncomputable section

namespace FurtherNotions.FormalSums

open CoherentNerve InfinityCat BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop := ⊤)

/-- **Ordinary homology satisfies ⊗-excision.** -/
theorem isExcisive_chains [IsManifoldProperty P] :
    IsExcisive B CatInftyTimes.proj.{0} (chains B P) :=
  SpacesExcision.isExcisive (isSymMonFunctor_chains B P) nerveMap_single_comp_ofSpaces
    (fun g hg => isInvertibleEdge_of_edge_eq (f := SSet.Edge.map _ _) rfl
      ((chainsKan.isInvertibleEdge g hg).map (mapOfEnriched SpacesInCat.kanToCat ≫ singleCat.hom)))
    fun U hU hX => isColimitCocone_chainsCat (chainsKan.isColimitCocone_bar U hU hX)

/-- **Ordinary homology is continuous.** -/
theorem isContinuous_chains : IsContinuous B CatInftyTimes.proj.{0} (chains B P) :=
  SpacesContinuity.isContinuous nerveMap_single_comp_ofSpaces fun c hι hX =>
    isColimitCocone_chainsCat (chainsKan.isUnion c hι hX).isColimitCocone

end FurtherNotions.FormalSums

end
