import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CatTransfer.UniverseLifts
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedFamily
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Assembly
import Canon.Lemmas.InfinityCat.LeftStraighten.StepA
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemsToNerve
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition

/-!
# Pullback of left fibrations along a localisation is fully faithful

Let `L : C ⟶ D` be a localisation of quasicategories.  Restriction of diagrams of spaces along `L`
is full and faithful on homotopy categories, so by straightening pullback of left fibrations is.
Hence every map over `C` between pullbacks is homotopic over the base to the pullback of a map
over `D`, and two maps over `D` with homotopic pullbacks are homotopic.

## Main results

* `FurtherTheory.LocalizationBaseChange.full_faithful_leftFibrationPullback`
* `FurtherTheory.LocalizationBaseChange.exists_homotopy_pullback`
* `FurtherTheory.LocalizationBaseChange.exists_homotopy_of_pullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
  Opposite MonoidalClosed InfinityCat
open InfinityFoundations (leftFibrationPullback leftFibrationCategory pullbackOver
  pullbackEnrichedFunctor pullbackOverMap isPullback_pullbackOver underlying_pullback_map_left
  underlying_pullback_map_hom)

noncomputable section

namespace FurtherTheory.LocalizationBaseChange

/-- A map naturally equivalent to a full and faithful one on homotopy categories is one. -/
theorem full_faithful_of_areNaturallyEquivalent {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] {f g : A ⟶ B} (h : AreNaturallyEquivalent f g)
    (hf : (hoFunctor.map f).toFunctor.Full ∧ (hoFunctor.map f).toFunctor.Faithful) :
    (hoFunctor.map g).toFunctor.Full ∧ (hoFunctor.map g).toFunctor.Faithful := by
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  obtain ⟨hf₁, hf₂⟩ := hf
  exact ⟨Functor.Full.of_iso η, Functor.Faithful.of_iso η⟩

/-- A composite of maps full and faithful on homotopy categories is one. -/
theorem full_faithful_comp {A B B' : SSet.{u}} {f : A ⟶ B} {g : B ⟶ B'}
    (hf : (hoFunctor.map f).toFunctor.Full ∧ (hoFunctor.map f).toFunctor.Faithful)
    (hg : (hoFunctor.map g).toFunctor.Full ∧ (hoFunctor.map g).toFunctor.Faithful) :
    (hoFunctor.map (f ≫ g)).toFunctor.Full ∧ (hoFunctor.map (f ≫ g)).toFunctor.Faithful := by
  obtain ⟨hf₁, hf₂⟩ := hf
  obtain ⟨hg₁, hg₂⟩ := hg
  rw [hoFunctor.map_comp]
  exact ⟨inferInstanceAs ((hoFunctor.map f).toFunctor ⋙ (hoFunctor.map g).toFunctor).Full,
    inferInstanceAs ((hoFunctor.map f).toFunctor ⋙ (hoFunctor.map g).toFunctor).Faithful⟩

/-- An equivalence is full and faithful on homotopy categories. -/
theorem full_faithful_of_isEquivalence {A B : SSet.{u}} {f : A ⟶ B} (h : IsEquivalence f) :
    (hoFunctor.map f).toFunctor.Full ∧ (hoFunctor.map f).toFunctor.Faithful := by
  have := isEquivalence_hoFunctor_map h
  exact ⟨inferInstance, inferInstance⟩

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {S : C _⦋1⦌ → Prop} {L : C ⟶ D}
  (hL : IsLocalizationAt S L)

include hL

/-- Restriction along a localisation in a larger universe is full and faithful on homotopy
categories. -/
theorem full_faithful_pre_uliftMap (E : SSet.{u + 1}) [Quasicategory E] :
    (hoFunctor.map ((pre (SSet.uliftFunctor.{u + 1, u}.map L)).app E)).toFunctor.Full ∧
      (hoFunctor.map ((pre (SSet.uliftFunctor.{u + 1, u}.map L)).app E)).toFunctor.Faithful := by
  obtain ⟨L₀, i, _, hiS, hiL, hi⟩ := CatTransfer.exists_isLocalization_uliftMap.{u, u + 1} S
  obtain ⟨T, hT, hiT⟩ := exists_isEquivalence_of_isLocalizationAt
    (LocalizationExistence.isLocalizationAt_of_liftsInverting i hiS hiL) hL
  obtain ⟨h₁, h₂, -⟩ := (isLocalizationAt_mem_of_isLocalization hi).2 E inferInstance
  have h := full_faithful_comp
    (full_faithful_of_isEquivalence
      (CatTransfer.isEquivalence_pre (CatTransfer.isEquivalence_uliftMap hT) E))
    ⟨h₁, h₂⟩
  refine full_faithful_of_areNaturallyEquivalent ?_ h
  rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp]
  exact (areNaturallyEquivalent_iff_natEquiv.2 hiT).uliftMap.pre

/-- **Pullback of left fibrations along a localisation is full and faithful on homotopy
categories.** -/
theorem full_faithful_leftFibrationPullback :
    (hoFunctor.map (leftFibrationPullback L)).toFunctor.Full ∧
      (hoFunctor.map (leftFibrationPullback L)).toFunctor.Faithful := by
  obtain ⟨Φ, hΦ, hnat, -⟩ := InfinityFoundations.exists_straightening_of_spans
    LeftStraighten.leftSystemsToFunctors LeftStraighten.leftSystemsToNerve
    LeftStraighten.trivialFibrations_leftSystemsToFunctors
    LeftStraighten.trivialFibrations_leftSystemsToNerve
    (fun f => LeftStraighten.leftSystemsBaseChange f)
    (fun f => LeftStraighten.leftSystemsBaseChange_toFunctors f)
    fun f => LeftStraighten.leftSystemsBaseChange_toNerve f
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨_, _, G, hG₁, hG⟩ := id (hΦ D)
  have : Quasicategory (leftFibrationCategory C) := (hΦ C).2.1
  have hG' : IsEquivalence G := ⟨inferInstance, inferInstance, Φ D, hG.symm, hG₁.symm⟩
  refine full_faithful_of_areNaturallyEquivalent ?_
    (full_faithful_comp (full_faithful_of_isEquivalence hG')
      (full_faithful_comp (full_faithful_pre_uliftMap hL SSet.infinityCategoryOfSpaces.{u})
        (full_faithful_of_isEquivalence (hΦ C))))
  have h₁ := (areNaturallyEquivalent_iff_natEquiv.2 (hnat D C L)).comp_left G
  have h₂ := hG.comp_right (leftFibrationPullback L)
  rw [Category.id_comp, Category.assoc] at h₂
  exact h₁.trans h₂

/-- Every map over `C` between pullbacks is homotopic over the base to the pullback of a map over
`D`. -/
theorem exists_homotopy_pullback (X Y : SSet.LFib D) (h : (pullbackOver L X.obj).left ⟶ Y.obj.left)
    (hh : h ≫ Y.obj.hom = pullbackOverMap L X.obj ≫ X.obj.hom) :
    ∃ (g : X ⟶ Y) (H : (pullbackOver L X.obj).left ⊗ Δ[1] ⟶ Y.obj.left),
      H ≫ Y.obj.hom = fst _ _ ≫ pullbackOverMap L X.obj ≫ X.obj.hom ∧
        ι₀ ≫ H = pullbackOverMap L X.obj ≫ g.hom.left ∧ ι₁ ≫ H = h := by
  have : Quasicategory (SimplicialNerve (SSet.LFib C)) := SSet.LFib.quasicategory_nerve C
  have : Quasicategory (SimplicialNerve (SSet.LFib D)) := SSet.LFib.quasicategory_nerve D
  let P := pullbackEnrichedFunctor L
  have hP : (hoFunctor.map (CoherentNerve.mapOfEnriched P)).toFunctor.Full :=
    (full_faithful_leftFibrationPullback hL).1
  have sq := isPullback_pullbackOver L Y.obj
  have sqX := isPullback_pullbackOver L X.obj
  let m : P.obj X ⟶ P.obj Y := ObjectProperty.homMk (Over.homMk
    (sq.lift h (pullbackOver L X.obj).hom (hh.trans sqX.w)) (sq.lift_snd _ _ _))
  obtain ⟨a, e, he₁, he₀⟩ := CoherentNerve.exists_edge_of_full P hP (homEquiv' _ _ m)
  obtain ⟨g, rfl⟩ := (homEquiv' X Y).surjective a
  obtain ⟨H, hH, H₀, H₁⟩ : ∃ H : (pullbackOver L X.obj).left ⊗ Δ[1] ⟶ (pullbackOver L Y.obj).left,
      H ≫ (pullbackOver L Y.obj).hom = fst _ _ ≫ (pullbackOver L X.obj).hom ∧
        ι₀ ≫ H = (show (pullbackOver L X.obj).left ⟶ (pullbackOver L Y.obj).left from
          ((CoherentNerve.underlying P).map g).hom.left) ∧
        ι₁ ≫ H = sq.lift h (pullbackOver L X.obj).hom (hh.trans sqX.w) :=
    exists_homotopy_of_sHomEdge e (he₁.trans (CoherentNerve.map_app_homEquiv' P g)) he₀
  refine ⟨g, H ≫ pullbackOverMap L Y.obj, ?_, ?_, ?_⟩
  · rw [Category.assoc, sq.w, reassoc_of% hH, ← sqX.w]
  · rw [reassoc_of% H₀]
    exact underlying_pullback_map_left L g
  · rw [reassoc_of% H₁, sq.lift_fst]

/-- Two maps over `D` with pullbacks homotopic over the base are homotopic over the base. -/
theorem exists_homotopy_of_pullback (X Y : SSet.LFib D) (f g : X ⟶ Y)
    (H : (pullbackOver L X.obj).left ⊗ Δ[1] ⟶ Y.obj.left)
    (hH : H ≫ Y.obj.hom = fst _ _ ≫ pullbackOverMap L X.obj ≫ X.obj.hom)
    (H₀ : ι₀ ≫ H = pullbackOverMap L X.obj ≫ f.hom.left)
    (H₁ : ι₁ ≫ H = pullbackOverMap L X.obj ≫ g.hom.left) :
    ∃ H' : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left,
      H' ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom ∧ ι₀ ≫ H' = f.hom.left ∧ ι₁ ≫ H' = g.hom.left := by
  have : Quasicategory (SimplicialNerve (SSet.LFib C)) := SSet.LFib.quasicategory_nerve C
  have : Quasicategory (SimplicialNerve (SSet.LFib D)) := SSet.LFib.quasicategory_nerve D
  let P := pullbackEnrichedFunctor L
  have hP : (hoFunctor.map (CoherentNerve.mapOfEnriched P)).toFunctor.Faithful :=
    (full_faithful_leftFibrationPullback hL).2
  have sq := isPullback_pullbackOver L Y.obj
  have sqX := isPullback_pullbackOver L X.obj
  let H' := sq.lift H (fst _ _ ≫ (pullbackOver L X.obj).hom)
    (by rw [hH, sqX.w, Category.assoc])
  obtain ⟨e, he₁, he₀⟩ : ∃ e : (sHom (P.obj X) (P.obj Y)) _⦋1⦌,
      (sHom (P.obj X) (P.obj Y)).δ 1 e = homEquiv' _ _ ((CoherentNerve.underlying P).map f) ∧
        (sHom (P.obj X) (P.obj Y)).δ 0 e = homEquiv' _ _ ((CoherentNerve.underlying P).map g) :=
    exists_sHomEdge_of_mapOverHomotopy H' (sq.lift_snd _ _ _)
      (sq.hom_ext ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (sq.lift_fst _ _ _)).trans
          (H₀.trans (underlying_pullback_map_left L f).symm)))
        ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (sq.lift_snd _ _ _)).trans
          ((ι₀_fst_assoc _ _).trans (underlying_pullback_map_hom L f).symm))))
      (sq.hom_ext ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (sq.lift_fst _ _ _)).trans
          (H₁.trans (underlying_pullback_map_left L g).symm)))
        ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (sq.lift_snd _ _ _)).trans
          ((ι₁_fst_assoc _ _).trans (underlying_pullback_map_hom L g).symm))))
  obtain ⟨e', he₁', he₀'⟩ := CoherentNerve.exists_edge_of_faithful P hP
    (homEquiv' X Y f) (homEquiv' X Y g) e
    (he₁.trans (CoherentNerve.map_app_homEquiv' P _).symm)
    (he₀.trans (CoherentNerve.map_app_homEquiv' P _).symm)
  exact exists_homotopy_of_sHomEdge e' he₁' he₀'

end FurtherTheory.LocalizationBaseChange

end
