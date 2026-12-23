import Canon.InfinityCat.PreservesLimits
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Moving preservation of limits along equivalences

Preservation of small limits is stable under natural equivalence of maps into a quasicategory,
under composition with isomorphisms of sources, and holds for composites.

## Main results

* `InfinityCat.PreservesSmallLimits.of_areNaturallyEquivalent`
* `InfinityCat.PreservesSmallLimits.iso_comp`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y Z : SSet.{u}}

/-- A map equivalent to one that preserves small limits preserves them. -/
theorem PreservesSmallLimits.of_areNaturallyEquivalent [Quasicategory X] [Quasicategory Y]
    {F G : X ⟶ Y} (hF : PreservesSmallLimits.{w} F) (h : AreNaturallyEquivalent F G) :
    PreservesSmallLimits.{w} G := by
  intro K hK p c hc
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := JoyalHorn.quasicategory_op
  let d := (coneOpIso K p).hom.app _ (opObjEquiv.symm c)
  refine (mapsToLimit_iff_mapsToColimit_opposite G p c).2
    ((mapsToColimit_iff_isColimitCocone _ d).2 ?_)
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h.op (ι₁_coconeCylinder d)).2
    ((mapsToColimit_iff_isColimitCocone _ d).1
      ((mapsToLimit_iff_mapsToColimit_opposite F p c).1 (hF K hK p c hc)))

/-- An equivalence preserves small limits. -/
theorem IsEquivalence.preservesSmallLimits {F : X ⟶ Y} (hF : IsEquivalence F) :
    PreservesSmallLimits.{w} F := by
  intro K _ p c hc
  exact (mapsToLimit_iff_mapsToColimit_opposite F p c).2 ((hF.op.mapsToColimit_iff _).2
    ((isLimitCone_iff_isColimitCocone_coneOpIso K p c).1 hc))

/-- A composite of maps that preserve small limits preserves small limits. -/
theorem PreservesSmallLimits.comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : PreservesSmallLimits.{w} F)
    (hG : PreservesSmallLimits.{w} G) : PreservesSmallLimits.{w} (F ≫ G) := fun K hK p c hc => by
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K hK p c hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K hK _ c₁ h₁
  rw [← Category.assoc]
  exact ⟨c₂, by rw [a₂, a₁]; rfl,
    by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- Preservation of small limits does not change along an isomorphism of sources. -/
theorem PreservesSmallLimits.iso_comp [Quasicategory X] (e : X ≅ Y) {G : Y ⟶ Z}
    (hG : PreservesSmallLimits.{w} G) : PreservesSmallLimits.{w} (e.hom ≫ G) :=
  (isEquivalence_of_isIso e.hom).preservesSmallLimits.comp hG

end InfinityCat
