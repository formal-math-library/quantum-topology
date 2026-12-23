import Canon.Lemmas.Links2.CharacterValuation.Laurent
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Laurent polynomials with exponents in a subgroup

The embedding of the group ring of a subgroup of the integers in the field of Laurent series is
strongly Hughes-free, and its division closure consists of series with exponents in this subgroup.
-/

namespace Published2.CharacterValuation

open Group.BiOrder HughesFree MonoidAlgebra

variable (H : Subgroup (Multiplicative ℤ))

/-- The division closure of a subgroup consists of the series with exponents in it. -/
theorem divisionClosure_le_subfield (L : Subgroup H) :
    divisionClosure (laurent.comp (mapDomainRingHom ℚ H.subtype)) L ≤
      Series.subfield (L.map H.subtype) := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← x.sum_coeff_single, Finsupp.sum, map_sum]
  refine sum_mem fun g hg b hb => ⟨g, hx hg, ?_⟩
  rw [RingHom.comp_apply, mapDomainRingHom_apply, mapDomain_single, laurent_single] at hb
  exact by_contra fun h => hb (Series.coeff_single_of_ne _ (Ne.symm h))

theorem isStronglyHughesFree_laurent_comp :
    IsStronglyHughesFree (laurent.comp (mapDomainRingHom ℚ H.subtype)) := by
  refine fun L s a hs ha h => Series.eq_zero_of_sum_mul (s := s) (H := L.map H.subtype)
    (g := fun g => (g : Multiplicative ℤ)) (fun g hg g' hg' hL => hs hg hg' (QuotientGroup.eq.2 ?_))
    (fun g hg => divisionClosure_le_subfield H L (ha g hg)) ?_
  · obtain ⟨l, hl, hl'⟩ := hL
    rwa [← show l = g⁻¹ * g' from Subtype.ext hl']
  · simpa [laurent_single] using h

end Published2.CharacterValuation
