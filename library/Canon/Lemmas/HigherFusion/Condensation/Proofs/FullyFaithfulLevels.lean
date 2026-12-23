/-
Fully faithful functors of higher categories, by the levels of their spaces of morphisms.
-/
import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.Checks.Proofs.HigherCat.CompleteEquivalences
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects

/-!
# Fully faithful functors between complete Segal spaces

The morphisms between two objects of a complete (n+1)-fold Segal space form a complete n-fold Segal
space, and there the equivalences are the levelwise weak equivalences.

* `HigherFusion.isFullyFaithful_iff_forall_isWeakEquivalence`
-/

universe u

open CategoryTheory HigherCat

namespace HigherFusion

/-- **Fully faithful functors.**  A map of complete (n+1)-fold Segal spaces is fully faithful when
the maps that it induces on the n-fold Segal spaces of morphisms are weak equivalences in every
level. -/
theorem isFullyFaithful_iff_forall_isWeakEquivalence {n : ℕ}
    {C K : NUpleSimplicialSpace.{u} (n + 1)} (hC : IsCompleteNFoldSegal C)
    (hK : IsCompleteNFoldSegal K) (f : C ⟶ K) :
    IsFullyFaithful f ↔ ∀ x x' k,
      IsWeakEquivalence ((NUpleSimplicialSpace.homSpaceMap f x x').app k) :=
  forall₂_congr fun x x' =>
    Checks.HomotopyCategory.isDwyerKanEquivalence_iff_forall_isWeakEquivalence
      (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hC x x')
      (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hK _ _) _

end HigherFusion
