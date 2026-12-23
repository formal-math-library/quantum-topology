import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Universal arrows and restriction to full parts

An arrow to a value of `G` at an object of a full part is universal for the restriction of `G` to
the part when it is universal for `G`.

## Main results

* `InfinityCat.IsUniversalArrow.comp_fullyFaithful`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A universal arrow at an object of a full part is universal for the restriction to the part. -/
theorem IsUniversalArrow.comp_fullyFaithful {S D E : SSet.{u}} [Quasicategory S] [Quasicategory D]
    [Quasicategory E] {i : S ⟶ D} (hi : IsFullyFaithful i) {G : D ⟶ E} {c : E _⦋0⦌}
    {s : S _⦋0⦌} {e : Edge c (G.app _ (i.app _ s))} (he : IsUniversalArrow G e) :
    IsUniversalArrow (d := s) (i ≫ G) e := by
  intro y
  obtain ⟨φ, ⟨σ, h₂, h₀, h₁⟩, hφ⟩ := he (i.app _ y)
  refine ⟨mapSpaceMap i s y ≫ φ, ⟨(mapSpaceMap i s y ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩,
    MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
      ((IsHomotopyEquivalence.isWeakEquivalence (isFullyFaithful_iff.1 hi _ _)).comp
        (IsHomotopyEquivalence.isWeakEquivalence hφ))⟩
  · rw [whisker_exchange_assoc, h₂, whiskerRight_snd_assoc]
    rfl
  · rw [whisker_exchange_assoc, h₀, ← Category.assoc, whiskerRight_mapSpaceMap_comp_eval,
      Category.assoc]
  · rw [whisker_exchange_assoc, h₁]
    exact (comp_whiskerRight_assoc _ _ _ _).symm

end InfinityCat
