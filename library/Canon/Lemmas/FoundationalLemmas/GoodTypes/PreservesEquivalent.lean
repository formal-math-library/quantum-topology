import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows

/-!
# Naturally equivalent functors preserve the same colimits

The colimit cocones are stable under natural equivalence of functors into a quasicategory.

## Main results

* `FoundationalLemmas.GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace FoundationalLemmas.GoodTypes

/-- Naturally equivalent functors into a quasicategory preserve the same colimits. -/
theorem preservesColimitsOfShape_iff_of_areNaturallyEquivalent {K X Y : SSet.{u}} [Quasicategory Y]
    {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) :
    PreservesColimitsOfShape K F ↔ PreservesColimitsOfShape K G :=
  ⟨fun hF c x hc => (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h hc.1).1 (hF c x hc),
    fun hG c x hc => (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h hc.1).2 (hG c x hc)⟩

end FoundationalLemmas.GoodTypes
