import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Descent for the sections of a left fibration

Every edge of a left fibration is coCartesian, so its coCartesian sections over a map are all the
maps over it.  Sections descend along a map exactly when restriction of maps over the base along
it is a weak equivalence.

## Main results

* `InfinityCat.MarkedPair.descends_iff_isWeakEquivalence_precomp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {X K C C' : SSet.{u}} {p : X ⟶ K}

/-- The sections of a left fibration over a map are the maps over it, compatibly with their
families. -/
theorem exists_iso_mapOver (hp : SSet.leftFibrations p) (u : C ⟶ K) :
    ∃ θ : sectionsOver p u ≅ mapOver u p, C ◁ θ.hom ≫ mapOver.ev u p =
      sectionFamily p (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨ψ, hψ⟩ := exists_hom_sectionsAt (q := p) (g := fst C (Δ[0] : SSet.{u}) ≫ u)
    (t := stdSimplex.obj₀Equiv.symm 0) (mapOver.ev u p) (by rw [mapOver.ev_comp, baseAt_fst])
    fun _ _ => SSet.leftFibrations.isCoCartesianEdge hp _
  have hl : sectionFamily p (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) ≫ p = fst _ _ ≫ u := by
    rw [sectionFamily_comp, baseAt_fst]
  refine ⟨⟨mapOver.curry u p (sectionFamily p (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0)) hl,
      ψ, sectionsAt_hom_ext ?_, mapOver.hom_ext u p ?_⟩,
    mapOver.whiskerLeft_curry_ev _ _ _ hl⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hψ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Sections of a left fibration descend** along a map exactly when restriction of the maps over
the base along it is a weak equivalence. -/
theorem descends_iff_isWeakEquivalence_precomp (hp : SSet.leftFibrations p) {u : C ⟶ K}
    (r : C' ⟶ C) :
    Descends p u r ↔
      HigherCat.IsWeakEquivalence (mapOver.precomp r (rfl : r ≫ u = r ≫ u) p) := by
  obtain ⟨θ, hθ⟩ := exists_iso_mapOver hp u
  obtain ⟨θ', hθ'⟩ := exists_iso_mapOver hp (r ≫ u)
  have := hp.kanComplex_mapOver u
  have := hp.kanComplex_mapOver (r ≫ u)
  have := quasicategory_sectionsOver hp.innerFibration u
  have := quasicategory_sectionsOver hp.innerFibration (r ≫ u)
  have h : restriction p r rfl ≫ θ'.hom = θ.hom ≫ mapOver.precomp r rfl p := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hθ', restriction_family,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, hθ]
  rw [← isEquivalence_iff_isWeakEquivalence]
  refine ⟨fun hd => IsEquivalence.of_comp_left (isEquivalence_of_isIso θ.hom) ?_, fun hd => ?_⟩
  · exact h ▸ IsEquivalence.comp hd (isEquivalence_of_isIso θ'.hom)
  · exact IsEquivalence.of_comp_right (isEquivalence_of_isIso θ'.hom)
      (h.symm ▸ (isEquivalence_of_isIso θ.hom).comp hd)

end InfinityCat.MarkedPair
