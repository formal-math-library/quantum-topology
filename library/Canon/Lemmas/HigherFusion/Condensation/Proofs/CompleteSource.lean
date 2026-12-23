import Canon.Lemmas.HigherFusion.Condensation.Proofs.IdentityMonads

/-!
# Functors from categories with all condensates

A category with all condensates contains the condensates of its objects in every larger category: a
fully faithful functor out of it is an equivalence as soon as every object of the target is a
condensate of an image.

## Main results

* `HigherFusion.Condensation.isDwyerKanEquivalence_of_condensatesExhaust`
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- **Condensates of complete subcategories.**  If `C` has all condensates, a fully faithful functor
out of `C` is an equivalence when every object of its target is a condensate of an image. -/
theorem isDwyerKanEquivalence_of_condensatesExhaust {n : ℕ} {C D : InftyNCat.{u} (n + 1)}
    (f : C ⟶ D) (hf : IsFullyFaithful f.hom) (he : CondensatesExhaust f.hom)
    (hC : IsCondensationComplete C.space) (hD : IsLocallyCondensationComplete D.space) :
    IsDwyerKanEquivalence f.hom := by
  obtain ⟨K, g, hg, eg, cK⟩ := exists_extension D hD
  have hK := K.property
  have h : IsDwyerKanEquivalence (f ≫ g).hom :=
    (identityMonads_of_extension (f ≫ g) (isFullyFaithful_comp hK.1 hf hg) (fun z => by
      obtain ⟨y, hy⟩ := eg z
      obtain ⟨x, hx⟩ := he y
      exact ⟨x, condenses_trans hK.1 (fun k => hK.2.1 k.unop) (condenses_map g.hom hx) hy⟩)
      cK).2.1 ((isDwyerKanEquivalence_identityMonads_iff C hC.1).2 hC)
  exact isDwyerKanEquivalence_of_comp (g := g.hom)
    ⟨fun z => (h.1 z).imp' (objMap f.hom) fun _ => id, hg⟩ h D.property.1 hK.1

end HigherFusion.Condensation
