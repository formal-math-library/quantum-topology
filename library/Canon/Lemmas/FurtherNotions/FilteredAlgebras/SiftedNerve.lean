import Canon.Lemmas.FoundationalLemmas.Cofinal.OppositeCommas
import Canon.Lemmas.SSet.FilteredNerveHomotopy
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Filtered categories have sifted nerves

The comma categories of the diagonal of a filtered category are filtered, and nerves of filtered
categories are weakly contractible.  So the diagonal of the nerve is cofinal.

See more: Lurie, *Higher topos theory*, Section 5.5.8.

## Main results

* `FurtherNotions.isWeakEquivalence_nerve_of_isFiltered`: contractibility.
* `FurtherNotions.isSifted_nerve_of_isFiltered`: siftedness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace FurtherNotions

variable (C : Type u) [SmallCategory C] [IsFiltered C]

/-- The nerve of a filtered category is weakly contractible. -/
theorem isWeakEquivalence_nerve_of_isFiltered :
    HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve C)) :=
  (Ulift.isWeakEquivalence_iff_higherCat _).1 (isContractible_of_finite_nullhomotopic
    fun S _ p => exists_homotopy_const_nerve_of_isFiltered S p)

/-- **The nerve of a filtered category is sifted.** -/
theorem isSifted_nerve_of_isFiltered : InfinityCat.IsSifted (nerve C) := by
  refine ⟨⟨nerveEquiv.symm IsFiltered.nonempty.some⟩, ?_⟩
  have h : IsCofinal (nerveMap (Functor.diag C)) :=
    FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence _ fun y =>
      have := (Functor.diag C).final_iff_isFiltered_structuredArrow.1 inferInstance y
      isWeakEquivalence_nerve_of_isFiltered _
  exact h.comp_iso (nerveProdIso C C)

end FurtherNotions
