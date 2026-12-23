import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationValues

/-!
# Pullback of sections between spaces over a base

A map of spaces over `B` pulls coCartesian sections back, with all tuples, by restriction of
their families.  Pullbacks compose and, on homotopy categories, lie over pointed sets; pullback
to an end of a cylinder is fully faithful.

## Main definitions and results

* `LanglandsSpectral.sectionsPullback`: pullback, with `sectionsPullback_comp`.
* `LanglandsSpectral.sectionsFunctor`: pullback on homotopy categories.
* `LanglandsSpectral.partsValue_comp`: values pull back to values.
* `LanglandsSpectral.isEquivalence_sectionsFunctor_ι₀`, `isEquivalence_sectionsFunctor_ι₁`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {B E K K' K'' : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w}) {a : K ⟶ B} {a' : K' ⟶ B}
  {a'' : K'' ⟶ B}

/-- The coCartesian sections along a space over the base, with all tuples. -/
abbrev sectionsOn (a : K ⟶ B) : SSet.{w} :=
  coCartesianSections p (a ▷ NFin.{w})

/-- The homotopy category of the sections along a space. -/
abbrev SectionsHo (a : K ⟶ B) : Type w :=
  ((truncation 2).obj (sectionsOn p a)).HomotopyCategory

/-- The pointed set of a tuple of sections. -/
abbrev sectionsIndex (a : K ⟶ B) : SectionsHo p a ⥤ FinPtd.{w} :=
  indexFunctor (D := FinPtd.{w}) (coCartesianSectionsProj p (a ▷ NFin.{w}))

/-- Pullback of sections along a map of spaces over the base. -/
def sectionsPullback (f : K' ⟶ K) (hf : f ≫ a = a') : sectionsOn p a ⟶ sectionsOn p a' :=
  SSet.Subcomplex.lift ((coCartesianSections p _).ι ≫ (MonoidalClosed.pre f).app E ▷ NFin.{w})
    ((coCartesianSections_range_restrict_le p _ f).trans
      (le_of_eq (by rw [← MonoidalCategory.comp_whiskerRight, hf])))

/-- Pullback restricts the families. -/
theorem sectionsPullback_ι (f : K' ⟶ K) (hf : f ≫ a = a') :
    sectionsPullback p f hf ≫ (coCartesianSections p _).ι =
      (coCartesianSections p _).ι ≫ (MonoidalClosed.pre f).app E ▷ NFin.{w} := by
  rw [sectionsPullback, SSet.Subcomplex.lift_ι]

/-- An identification of sections keeps their families. -/
theorem eqToHom_coCartesianSections_ι {T : SSet.{w}} {q : E ⟶ T} {g g' : K ⊗ NFin.{w} ⟶ T}
    (e : g = g')
    (h : (coCartesianSections q g : SSet.{w}) = (coCartesianSections q g' : SSet.{w})) :
    eqToHom h ≫ (coCartesianSections q g').ι = (coCartesianSections q g).ι := by
  subst e
  exact Category.id_comp _

/-- Pullback is restriction of sections, read over the base of the source of the map. -/
theorem coCartesianSectionsRestrict_eqToHom (f : K' ⟶ K) (hf : f ≫ a = a') :
    coCartesianSectionsRestrict p (a ▷ NFin.{w}) f ≫
        eqToHom (by rw [← MonoidalCategory.comp_whiskerRight, hf]) =
      sectionsPullback p f hf := by
  rw [← cancel_mono (coCartesianSections p (a' ▷ NFin.{w})).ι, Category.assoc,
    eqToHom_coCartesianSections_ι (by rw [← MonoidalCategory.comp_whiskerRight, hf]),
    coCartesianSectionsRestrict, SSet.Subcomplex.lift_ι, sectionsPullback_ι]

/-- Pullbacks compose. -/
theorem sectionsPullback_comp (f : K' ⟶ K) (hf : f ≫ a = a') (g : K'' ⟶ K') (hg : g ≫ a' = a'') :
    sectionsPullback p f hf ≫ sectionsPullback p g hg =
      sectionsPullback p (g ≫ f) (by rw [Category.assoc, hf, hg]) := by
  rw [← cancel_mono (coCartesianSections p (a'' ▷ NFin.{w})).ι, Category.assoc, sectionsPullback_ι,
    sectionsPullback_ι, reassoc_of% (sectionsPullback_ι p f hf), MonoidalClosed.pre_map,
    NatTrans.comp_app]
  exact congrArg (_ ≫ ·) (MonoidalCategory.comp_whiskerRight _ _ _).symm

/-- Pullback along the identity is the identity. -/
theorem sectionsPullback_id : sectionsPullback p (𝟙 K) (Category.id_comp a) = 𝟙 _ := by
  rw [← cancel_mono (coCartesianSections p (a ▷ NFin.{w})).ι, sectionsPullback_ι,
    MonoidalClosed.pre_id, NatTrans.id_app, MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact Category.comp_id _

/-- Pullback lies over the pointed sets. -/
theorem sectionsPullback_proj (f : K' ⟶ K) (hf : f ≫ a = a') :
    sectionsPullback p f hf ≫ coCartesianSectionsProj p _ = coCartesianSectionsProj p _ := by
  rw [coCartesianSectionsProj, coCartesianSectionsProj, reassoc_of% (sectionsPullback_ι p f hf),
    whiskerRight_snd]

/-- Pullback on homotopy categories. -/
abbrev sectionsFunctor (f : K' ⟶ K) (hf : f ≫ a = a') : SectionsHo p a ⥤ SectionsHo p a' :=
  mapHomotopyCategory ((truncation 2).map (sectionsPullback p f hf))

/-- Pullback on homotopy categories lies over the pointed sets. -/
theorem sectionsFunctor_index (f : K' ⟶ K) (hf : f ≫ a = a') :
    sectionsFunctor p f hf ⋙ sectionsIndex p a' = sectionsIndex p a :=
  (mapHomotopyCategory_comp_indexFunctor _ _).trans
    (congrArg (indexFunctor (D := FinPtd.{w})) (sectionsPullback_proj p f hf))

/-- Pullbacks on homotopy categories compose. -/
theorem sectionsFunctor_comp (f : K' ⟶ K) (hf : f ≫ a = a') (g : K'' ⟶ K') (hg : g ≫ a' = a'') :
    sectionsFunctor p f hf ⋙ sectionsFunctor p g hg =
      sectionsFunctor p (g ≫ f) (by rw [Category.assoc, hf, hg]) :=
  ((congrArg Cat.Hom.toFunctor
    (SSet.hoFunctor.map_comp (sectionsPullback p f hf) (sectionsPullback p g hg))).symm).trans
    (congrArg (fun r => mapHomotopyCategory ((truncation 2).map r))
      (sectionsPullback_comp p f hf g hg))

/-- Pullback to the start of a cylinder is an equivalence. -/
theorem isEquivalence_sectionsFunctor_ι₀ [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (a : K ⟶ B) :
    (sectionsFunctor p (ι₀ : K ⟶ K ⊗ Δ[1]) (ι₀_fst_assoc (X := K) a)).IsEquivalence := by
  refine isEquivalence_hoFunctor_map ?_
  rw [← coCartesianSectionsRestrict_eqToHom]
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have h := isEquivalence_coCartesianSectionsRestrict_of_leftAnodyne hp
    ((fst K Δ[1] ≫ a) ▷ NFin.{w}) ι₀ (InfinityCat.leftAnodyne_ι₀ K)
  have := h.2.1
  exact h.comp (InfinityCat.isEquivalence_of_isIso _)

/-- Pullback to the end of a cylinder is an equivalence. -/
theorem isEquivalence_sectionsFunctor_ι₁ [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (a : K ⟶ B) :
    (sectionsFunctor p (ι₁ : K ⟶ K ⊗ Δ[1]) (ι₁_fst_assoc (X := K) a)).IsEquivalence := by
  have := isEquivalence_sectionsFunctor_ι₀ p hp a
  let F := sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _)
  have key : ∀ (v : K ⟶ K ⊗ Δ[1]) (hv : v ≫ fst K Δ[1] = 𝟙 K),
      F ⋙ sectionsFunctor p v (by rw [reassoc_of% hv]) = 𝟭 (SectionsHo p a) := fun v hv => by
    rw [sectionsFunctor_comp]
    simp only [hv]
    exact (congrArg (fun r => mapHomotopyCategory ((truncation 2).map r))
      (sectionsPullback_id p)).trans (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))
  have : (F ⋙ sectionsFunctor p (ι₀ : K ⟶ K ⊗ Δ[1]) (ι₀_fst_assoc (X := K) a)).IsEquivalence :=
    key ι₀ (ι₀_fst _) ▸ inferInstance
  have : F.IsEquivalence := Functor.isEquivalence_of_comp_right F
    (sectionsFunctor p (ι₀ : K ⟶ K ⊗ Δ[1]) (ι₀_fst_assoc (X := K) a))
  have : (F ⋙ sectionsFunctor p (ι₁ : K ⟶ K ⊗ Δ[1]) (ι₁_fst_assoc (X := K) a)).IsEquivalence :=
    key ι₁ (ι₁_fst _) ▸ inferInstance
  exact Functor.isEquivalence_of_comp_left F _

section Values

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {W C : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {s : partPoints ω σ ⟶ E}
  (γ : C ⟶ nerve (SubOperation π σ)) (H : K ⊗ C ⟶ W)
  (hω : H ≫ ω = snd K C ≫ γ ≫ nerveMap (SubOperation.toOperation σ))
  (hβ : H ≫ β = fst K C ≫ a)

/-- The value on a pulled-back family of points is the pullback of the value. -/
theorem partsValue_comp (hs : IsCorrespondenceSection ω β p σ s) (f : K' ⟶ K) (hf : f ≫ a = a')
    {H' : K' ⊗ C ⟶ W} (hH : f ▷ C ≫ H = H')
    (hω' : H' ≫ ω = snd K' C ≫ γ ≫ nerveMap (SubOperation.toOperation σ))
    (hβ' : H' ≫ β = fst K' C ≫ a') :
    partsValue γ H' hω' a' hβ' hs =
      partsValue γ H hω a hβ hs ≫ sectionsPullback p f hf := by
  subst hH
  rw [← coCartesianSectionsRestrict_eqToHom]
  exact partsValue_comp_restrict γ H hω a hβ hs f hf hω' hβ'

end Values

end LanglandsSpectral
