import Canon.Bridge.Proofs.InfinityCat.LeftFibrationLocalization
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.SegalRow.Proofs.Localization
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.StrictCore
import Canon.Lemmas.Quasicategory.ShapeIso

/-!
# Infinity-categories are a full subcategory of simplicial spaces

Complete n-fold Segal spaces are strict diagrams of spaces on the opposite of `Δⁿ`.  Their
localisation at the levelwise weak equivalences is a full subcategory of the infinity-category of
diagrams of spaces.  For `n = 1` this localisation is the infinity-category of infinity-categories.

See more: Lurie, *Higher topos theory*, 4.2.4.4; Joyal and Tierney, *Quasi-categories vs Segal
spaces*.

## Main results

* `InfinityCat.exists_isFullyFaithful_strictDiagrams`: the localisation for all `n`.
* `InfinityCat.exists_isFullyFaithful_simplicialSpaces`: the one for `n = 1`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

open DiagramRectification

/-- The diagram of Kan complexes that an (∞,n)-category is. -/
def toKanDiagrams (n : ℕ) :
    InftyNCat.{u} n ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Kan.{u} where
  obj X := ObjectProperty.lift _ X.obj fun I => X.property.2.1 I.unop
  map f :=
    { app := fun I => ObjectProperty.homMk (f.hom.app I)
      naturality := fun _ _ g => ObjectProperty.hom_ext _ (f.hom.naturality g) }

/-- The inclusion of a class of left fibrations is fully faithful on infinity-categories. -/
theorem isFullyFaithful_mapOfEnriched_inclusion {S : SSet.{u}}
    (Q : ObjectProperty (SSet.LFib S)) :
    IsFullyFaithful (CoherentNerve.mapOfEnriched (SSet.LFib.inclusion Q)) := by
  have : (SimplicialNerve Q.FullSubcategory).Quasicategory :=
    SSet.LFib.quasicategory_nerve_fullSubcategory Q
  have : (SSet.LFib.nerve S).Quasicategory := SSet.LFib.quasicategory_nerve S
  have h := isEquivalence_of_isIso (SSet.LFib.toFullSubcomplex Q)
  have := h.2.1
  have hι : IsFullyFaithful
      (SSet.fullSubcomplex (SSet.LFib.nerve S) (SSet.LFib.nerveVertices Q)).ι :=
    isFullyFaithful_fullSubcomplex_ι (X := SSet.LFib.nerve S) (SSet.LFib.nerveVertices Q)
  exact isFullyFaithful_comp_of_quasicategory h.isFullyFaithful_mapSpace hι

/-- On nerves the inclusion of a class of left fibrations is the inclusion of categories. -/
theorem ofNerve_comp_mapOfEnriched_inclusion {S : SSet.{u}} (Q : ObjectProperty (SSet.LFib S)) :
    CoherentNerve.ofNerve Q.FullSubcategory ≫
        CoherentNerve.mapOfEnriched (SSet.LFib.inclusion Q) =
      nerveMap Q.ι ≫ CoherentNerve.ofNerve (SSet.LFib S) :=
  (CoherentNerve.ofNerve_comp_mapOfEnriched (SSet.LFib.inclusion Q)).trans
    (congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve _)
      (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
        ((CoherentNerve.underlying_map _ f).trans
          ((SimplicialCategory.homEquiv' _ _).symm_apply_eq.2 rfl)).trans
            ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The family of all strict diagrams is the evaluation of diagrams of Kan complexes. -/
theorem braiding_uncurry_toKanDiagrams (n : ℕ) :
    (β_ _ _).hom ≫ MonoidalClosed.uncurry (nerveMap (toKanDiagrams.{0} n) ≫
        MonoidalClosed.curry (LeftStraighten.evalChains (𝟙 (nerve (Fin n → SimplexCategory)ᵒᵖ)) ≫
          CoherentNerve.ofNerve Kan.{0}) ≫
        (MonoidalClosed.pre (Supplements.chainsIso.{1} n).hom).app _) =
      Supplements.strictFamily (ObjectProperty.ι (IsCompleteNFoldSegal.{0} (n := n)))
        fun X I => X.property.2.1 I.unop := by
  rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  simp only [← Category.assoc]
  refine congrArg (· ≫ CoherentNerve.ofNerve Kan.{0}) ?_
  ext d ⟨s, x⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i k f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let s' : ComposableArrows (InftyNCat.{0} n) _ := s
  let x' : ComposableArrows (DeltaN.{1} n)ᵒᵖ _ := x
  exact ObjectProperty.hom_ext _ ((s'.map f).hom.naturality (Quiver.Hom.op (x'.map f).unop))

/-- **(∞,n)-categories are a full subcategory of diagrams of spaces**: the localisation of complete
n-fold Segal spaces at the levelwise weak equivalences has a fully faithful functor to diagrams of
spaces that takes every complete n-fold Segal space to its diagram. -/
theorem exists_isFullyFaithful_strictDiagrams (n : ℕ) :
    ∃ (E : SSet.{1}) (_ : E.Quasicategory) (L : nerve (InftyNCat.{0} n) ⟶ E)
      (G : E ⟶ (ihom (NDelta.{1} n)).obj (SimplicialNerve Kan.{0})),
      SSet.IsLocalizationAt (nerveEdges (levelwiseWeakEquivalences.{0} n)) L ∧
        IsFullyFaithful G ∧ AreNaturallyEquivalent
          ((β_ _ _).hom ≫ MonoidalClosed.uncurry (L ≫ G))
          (Supplements.strictFamily (ObjectProperty.ι (IsCompleteNFoldSegal.{0} (n := n)))
            fun X I => X.property.2.1 I.unop) := by
  have : (SimplicialNerve Kan.{0}).Quasicategory := SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨K, η, hK, hη⟩ := HigherCat.exists_functor_isWeakEquivalence_kanComplex.{0}
  let S : SSet.{0} := nerve (Fin n → SimplexCategory)ᵒᵖ
  have hS : (SSet.LFib.nerve S).Quasicategory := SSet.LFib.quasicategory_nerve S
  have : (InfinityFoundations.leftFibrationCategory S).Quasicategory := hS
  let C (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ Kan.{0}) : Prop :=
    IsCompleteNFoldSegal (F ⋙ ObjectProperty.ι _ : NUpleSimplicialSpace.{0} n)
  have hC ⦃F F' : (Fin n → SimplexCategory)ᵒᵖ ⥤ Kan.{0}⦄ (φ : F ⟶ F')
      (hφ : objectwiseHomotopyEquivalences φ) : C F ↔ C F' :=
    isCompleteNFoldSegal_iff_of_isWeakEquivalence (Functor.whiskerRight φ _)
      ((objectwiseHomotopyEquivalences_iff φ).1 hφ) (fun I => (F.obj I).property)
      fun I => (F'.obj I).property
  let Q : ObjectProperty (SSet.LFib S) := fun X => C ((kanPoints K hK).obj X)
  have hQ ⦃X Y : SSet.LFib S⦄ (f : X ⟶ Y) (hf : SSet.LFib.fibrewiseWeakEquivalences _ f) :
      Q X ↔ Q Y := hC _ (objectwiseHomotopyEquivalences_kanPoints_map (hK := hK) hη hf)
  have hs (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ Kan.{0}) : sectionsIn Q F ↔ C F :=
    (hC _ (objectwiseHomotopyEquivalences_diagramCounit (hK := hK) hη F)).trans
      (hC _ (objectwiseHomotopyEquivalences_diagramUnit (hK := hK) hη F)).symm
  let r : InftyNCat.{0} n ⥤ (sectionsIn Q).FullSubcategory :=
    (sectionsIn Q).lift (toKanDiagrams n) fun X => (hs _).2 X.property
  let s : (sectionsIn Q).FullSubcategory ⥤ InftyNCat.{0} n :=
    ObjectProperty.lift _ ((sectionsIn Q).ι ⋙ (Functor.whiskeringRight _ _ _).obj
      (ObjectProperty.ι _)) fun F => (hs _).1 F.property
  have : (SimplicialNerve Q.FullSubcategory).Quasicategory :=
    SSet.LFib.quasicategory_nerve_fullSubcategory Q
  have hL := isLocalizationAt_nerveMap_comp_of_zigzag
    (T := levelwiseWeakEquivalences.{0} n)
    (isLocalizationAt_nerveMap_restrictSections hQ (SSet.LFib.isLocalizationAt_ofNerve hQ)) r s
    (fun X Y f hf => (objectwiseHomotopyEquivalences_iff _).2 fun I => hf I.unop)
    (fun F F' φ hφ I => (objectwiseHomotopyEquivalences_iff _).1 hφ (op I))
    (𝟙 _) (MA := 𝟭 _) { app := fun X => 𝟙 X, naturality := fun _ _ _ => rfl }
    (fun X I => isWeakEquivalence_id _) (fun X I => isWeakEquivalence_id _)
    (𝟙 _) (MB := 𝟭 _) { app := fun X => 𝟙 X, naturality := fun _ _ _ => rfl }
    (fun F => (objectwiseHomotopyEquivalences_iff _).2 fun _ => isWeakEquivalence_id _)
    (fun F => (objectwiseHomotopyEquivalences_iff _).2 fun _ => isWeakEquivalence_id _)
  obtain ⟨Φ, hΦ, hnat⟩ := LeftStraighten.exists_straightening_of_diagrams (𝟙 S)
  obtain ⟨-, -, Ψ, h₁, h₂⟩ := id hΦ
  have hΨ : IsEquivalence Ψ := ⟨inferInstance, inferInstance, Φ, h₂.symm, h₁.symm⟩
  let j : SimplicialNerve Q.FullSubcategory ⟶ InfinityFoundations.leftFibrationCategory S :=
    CoherentNerve.mapOfEnriched (SSet.LFib.inclusion Q)
  let p := (MonoidalClosed.pre (Supplements.chainsIso.{1} n).hom).app (SimplicialNerve Kan.{0})
  have : IsIso p := SSet.ShapeIso.isIso_pre_app _ _
  refine ⟨_, inferInstance, _, j ≫ Ψ ≫ p, hL, isFullyFaithful_comp_of_quasicategory
    (isFullyFaithful_mapOfEnriched_inclusion Q)
      (hΨ.comp (isEquivalence_of_isIso p)).isFullyFaithful_mapSpace, ?_⟩
  rw [← braiding_uncurry_toKanDiagrams]
  refine AreNaturallyEquivalent.comp_left (AreNaturallyEquivalent.uncurry ?_) _
  have e : (nerveMap r ≫ nerveMap (restrictSections Q) ≫
      CoherentNerve.ofNerve Q.FullSubcategory) ≫ j =
        nerveMap (toKanDiagrams n) ≫ nerveMap sectionsFunctor ≫ CoherentNerve.ofNerve _ := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (nerveMap r ≫ nerveMap (restrictSections Q) ≫ ·)
      (ofNerve_comp_mapOfEnriched_inclusion Q)
  have h := ((areNaturallyEquivalent_of_natEquiv hnat).symm.comp_left
    (nerveMap (toKanDiagrams n))).comp_right (Ψ ≫ p)
  have h' := (h₁.symm.comp_left (nerveMap (toKanDiagrams n) ≫ MonoidalClosed.curry
    (LeftStraighten.evalChains (𝟙 S) ≫ CoherentNerve.ofNerve Kan.{0}))).comp_right p
  rw [← Category.assoc, e]
  simp only [Category.assoc, Category.id_comp] at h h' ⊢
  exact h.trans h'

/-- **Infinity-categories are a full subcategory of simplicial spaces**, by a functor that takes the
infinity-category of a complete Segal space to its diagram of spaces. -/
theorem exists_isFullyFaithful_simplicialSpaces :
    ∃ G : CatInfty.{0} ⟶ (ihom (NDelta.{1} 1)).obj (SimplicialNerve Kan.{0}),
      IsFullyFaithful G ∧ AreNaturallyEquivalent
        (((nerveMap segalRow ≫ CoherentNerve.ofNerve CatObj ≫ G) ▷ _) ≫ (β_ _ _).hom ≫
          MonoidalClosed.uncurry (𝟙 _))
        (Supplements.strictFamily (ObjectProperty.ι (IsCompleteNFoldSegal.{0} (n := 1)))
          fun X I => X.property.2.1 I.unop) := by
  have : CatInfty.{0}.Quasicategory := Straightening.quasicategory_catInfty
  have : (SimplicialNerve Kan.{0}).Quasicategory := SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨E, _, L, G, hL, hG, h⟩ := exists_isFullyFaithful_strictDiagrams 1
  obtain ⟨T, hT, hTL⟩ := exists_isEquivalence_of_isLocalizationAt
    (B := CatInfty.{0}) isLocalizationAt_segalRow hL
  refine ⟨T ≫ G, isFullyFaithful_comp_of_quasicategory hT.isFullyFaithful_mapSpace hG, ?_⟩
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id]
  have h' : AreNaturallyEquivalent
      (nerveMap segalRow ≫ CoherentNerve.ofNerve CatObj.{0} ≫ T ≫ G) (L ≫ G) :=
    (areNaturallyEquivalent_of_natEquiv hTL).comp_right G
  exact (h'.uncurry.comp_left _).trans h

end InfinityCat

end
