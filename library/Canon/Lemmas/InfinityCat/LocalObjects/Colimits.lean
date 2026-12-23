import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Presentable.FullInclusionAdjoint

/-!
# Colimits in a reflective full subcategory

If the inclusion of a full subcategory `D` of a quasicategory `C` has a left adjoint `L`, the
counit is invertible, as the inclusion is fully faithful.  So a diagram in `D` is naturally
equivalent to its image under `L`, and `L` carries a colimit cocone in `C` to one in `D`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.7.4 and Proposition 5.5.4.15.

## Main results

* `InfinityCat.areNaturallyEquivalent_ι_comp`: the reflector restricts to the identity.
* `InfinityCat.hasColimitsOfShape_of_isLeftAdjoint_ι`: colimits in the subcategory.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)}
  {L : C ⟶ (fullSubcomplex C P : SSet.{u})}

/-- The reflector restricts to the identity on the full subcategory, up to natural equivalence. -/
theorem areNaturallyEquivalent_ι_comp (hL : IsLeftAdjoint L (fullSubcomplex C P).ι) :
    AreNaturallyEquivalent (𝟙 (fullSubcomplex C P : SSet.{u})) ((fullSubcomplex C P).ι ≫ L) := by
  have : Quasicategory (fullSubcomplex C P : SSet.{u}) := quasicategory_fullSubcomplex P
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (C := C') (D := fullQCat C' P)
    (F := ObjectProperty.homMk L) (G := fullQCatι C' P) hL
  refine AreNaturallyEquivalent.symm ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit, ?_⟩
  exact adj.isInvertibleTransformation_counit_fullQCatι

/-- **Colimits in a reflective full subcategory** exist when they do in the whole. -/
theorem hasColimitsOfShape_of_isLeftAdjoint_ι (hL : IsLeftAdjoint L (fullSubcomplex C P).ι)
    {K : SSet.{u}} (hK : HasColimitsOfShape K C) :
    HasColimitsOfShape K (fullSubcomplex C P : SSet.{u}) := by
  intro q
  let C' : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D' : SSet.QCat.{u} :=
    ⟨(fullSubcomplex C P : SSet.{u}), quasicategory_fullSubcomplex P⟩
  have : Quasicategory (fullSubcomplex C P : SSet.{u}) := D'.property
  let F : C' ⟶ D' := ObjectProperty.homMk L
  let G : D' ⟶ C' := ObjectProperty.homMk (fullSubcomplex C P).ι
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := G) hL
  obtain ⟨h, x, hh₀, hh⟩ := hK (q ≫ (fullSubcomplex C P).ι)
  have hhL : IsColimitCocone (h ≫ L) (L.app _ x) := adj.isColimitCocone_comp hh
  have hq : AreNaturallyEquivalent (ι₀ ≫ h ≫ L) q := by
    rw [← Category.assoc, hh₀, Category.assoc]
    have := (areNaturallyEquivalent_ι_comp hL).symm.comp_left q
    rwa [Category.comp_id] at this
  obtain ⟨h', x', h'₀, hh', -⟩ := hhL.exists_of_areNaturallyEquivalent hq
  exact ⟨h', x', h'₀, hh'⟩

end InfinityCat
