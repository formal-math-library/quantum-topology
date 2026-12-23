import Canon.Lemmas.InfinityCat.CoCartesianSectionsColimit
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.StableSections.Stable

/-!
# CoCartesian sections with stable fibres form a stable infinity-category

The coCartesian sections over a fixed map of a coCartesian fibration with stable fibres and exact
transports form a stable infinity-category, in which colimits of a shape that the fibres have and
the transports preserve exist and are detected by the evaluations (Lurie, *Higher algebra*,
Theorem 1.1.4.4).

## Main results

* `InfinityCat.isStableCategory_coCartesianSections`
* `InfinityCat.isColimitCocone_coCartesianSections_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K X S L : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {M : K ⟶ S} {g : K ⊗ Δ[0] ⟶ S}

/-- **Colimit cocones of coCartesian sections are detected by the evaluations.** -/
theorem isColimitCocone_coCartesianSections_iff (hq : IsCoCartesianFibration q)
    (hg : g = fst _ _ ≫ M) (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (ev : ∀ k, (coCartesianSections q g : SSet.{u}) ⟶ (fibre q (M.app _ k) : SSet.{u}))
    (hev : ∀ k, ev k ≫ (fibre q (M.app _ k)).ι = coCartesianSectionsEval q g k)
    {h : L ⊗ Δ[1] ⟶ (coCartesianSections q g : SSet.{u})}
    {x : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = const x) :
    IsColimitCocone h x ↔ ∀ k, IsColimitCocone (h ≫ ev k) ((ev k).app _ x) := by
  subst hg
  let φ := fullSectionsIsoCoCartesianSections q M
  rw [← isColimitCocone_comp_iso_iff φ.inv h x,
    isColimitCocone_fullSections_iff (E := Set.univ) hq hcol hF
      (fun _ _ => by exact ⟨fun h e _ => h e, fun h e => h e trivial⟩)
      (ι₁_comp_comp_eq_const φ.inv hx)]
  refine forall_congr' fun k => ?_
  have e : φ.inv ≫ fullSectionsValue q M _ k = ev k := by
    rw [fullSectionsValue_eq_iso_hom_comp q M k (hev k), Iso.inv_hom_id_assoc]
  rw [Category.assoc, ← e]
  rfl

/-- **Colimits of coCartesian sections exist.** -/
theorem hasColimitsOfShape_coCartesianSections (hq : IsCoCartesianFibration q)
    (hg : g = fst _ _ ≫ M) (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F) :
    HasColimitsOfShape L (coCartesianSections q g : SSet.{u}) := by
  subst hg
  exact HasColimitsOfShape.of_iso (fullSectionsIsoCoCartesianSections q M)
    (hasColimitsOfShape_fullSections (E := Set.univ) hq hcol hF
      fun _ _ => by exact ⟨fun h e _ => h e, fun h e => h e trivial⟩)

/-- **CoCartesian sections of a fibration with stable fibres and exact transports form a stable
infinity-category.** -/
theorem isStableCategory_coCartesianSections (hq : IsCoCartesianFibration q)
    (hg : g = fst _ _ ≫ M) (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hlim : ∀ s (d : (Λ[2, 2] : SSet.{u}) ⟶ (fibre q s : SSet.{u})),
      ∃ (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
        (x : (fibre q s : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x)
    (hcol : ∀ s, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧
      ∀ v, IsZeroVertex (fibre q s : SSet.{u}) v →
        IsZeroVertex (fibre q t : SSet.{u}) (F.app _ v)) :
    IsStableCategory (coCartesianSections q g : SSet.{u}) := by
  subst hg
  exact isStableCategory_of_iso (fullSectionsIsoCoCartesianSections q M)
    (isStableCategory_fullSections (E := Set.univ) hq hst hlim hcol hF
      fun _ _ => by exact ⟨fun h e _ => h e, fun h e => h e trivial⟩)

end InfinityCat
