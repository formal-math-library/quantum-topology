/-
Functors into the categories of morphisms and fully faithful functors.
-/
import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.Checks.Proofs.HigherCat.CompleteEquivalences
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.PairEquivalence
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance

/-!
# Fully faithful functors and functors into the categories of morphisms

A fully faithful functor `f : C ⟶ K` of complete higher categories induces, for every higher
category `A`, a bijection from the equivalence classes of functors from `A` to the morphisms from
`x` to `x'` in `C` to those of functors from `A` to the morphisms from `f x` to `f x'` in `K`.

* `HigherFusion.IsFullyFaithful.bijective_mapπ₀_postcomp`
-/

open CategoryTheory Simplicial Opposite HigherCat

universe u

noncomputable section

namespace HigherFusion

variable {n : ℕ} {C K : NUpleSimplicialSpace.{u} (n + 1)}

/-- A fully faithful functor of complete higher categories is bijective on the classes of functors
into the categories of morphisms. -/
theorem IsFullyFaithful.bijective_mapπ₀_postcomp {f : C ⟶ K} (hf : IsFullyFaithful f)
    (hC : IsCompleteNFoldSegal C) (hK : IsCompleteNFoldSegal K) (A : NUpleSimplicialSpace.{u} n)
    (x x' : C.Obj) :
    Function.Bijective
      (SSet.mapπ₀ (coherentNat.postcomp A (NUpleSimplicialSpace.homSpaceMap f x x'))) := by
  have kC := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hC.1
  have kK := FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hK.1
  have h := FurtherTheorems.TangleHypothesis.isWeakEquivalence_postcomp A _
    ((Checks.HomotopyCategory.isDwyerKanEquivalence_iff_forall_isWeakEquivalence
      (PairEquivalence.isCompleteNFoldSegal_homSpace hC x x')
      (PairEquivalence.isCompleteNFoldSegal_homSpace hK _ _) _).1 (hf x x'))
    (kanComplex_homSpace_obj kC _ _) (kanComplex_homSpace_obj kK _ _)
  exact bijective_mapπ₀_of_bijective_precomp fun S => h (discrete.obj S)

end HigherFusion
