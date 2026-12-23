import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Fibrant replacement of chain complexes and localisations

Reindexing turns the fibrant chain complexes into the cochain complexes with the lifting property
against monomorphic quasi-isomorphisms, that is the K-injective complexes of injective objects.
In a Grothendieck abelian category there is so a functorial monomorphic quasi-isomorphism into a
fibrant chain complex.  Composed with the nerve of the replacement, a localisation of the nerve of
the fibrant complexes at quasi-isomorphisms is a localisation of the nerve of all chain complexes.

## Main results

* `InfinityCat.isFibrantComplex_iff_isKInjective`
* `InfinityCat.exists_functorial_fibrant_replacement`
* `InfinityCat.exists_isLocalization_chainComplex`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet ZeroObject

noncomputable section

namespace InfinityCat

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Reindexing chain complexes as cochain complexes preserves and reflects
quasi-isomorphisms. -/
lemma quasiIso_cochainComplexEquivalence_functor_map_iff {M N : ChainComplex A ℤ} (f : M ⟶ N) :
    QuasiIso ((ChainComplex.cochainComplexEquivalence A).functor.map f) ↔ QuasiIso f := by
  simp only [quasiIso_iff]
  refine Equiv.forall_congr (Equiv.neg ℤ) fun n ↦ ?_
  rw [Equiv.neg_apply, quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    quasiIsoAt_iff' f (-n + 1) (-n) (-n - 1) (by simp) (by simp)]
  refine ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (HomologicalComplex.restriction.sc'Iso M ComplexShape.embeddingUpIntDownInt
      (n - 1) n (n + 1) (by simp; omega) (by simp) (by simp; omega) (by simp) (by simp))
    (HomologicalComplex.restriction.sc'Iso N ComplexShape.embeddingUpIntDownInt
      (n - 1) n (n + 1) (by simp; omega) (by simp) (by simp; omega) (by simp) (by simp)) ?_)
  ext <;>
    simp [ChainComplex.cochainComplexEquivalence, HomologicalComplex.restrictionMap,
      HomologicalComplex.restrictionXIso, HomologicalComplex.shortComplexFunctor'] <;>
    exact (eqToHom_naturality (fun i ↦ f.f i) (by simp; try omega)).symm

/-- A chain complex is fibrant exactly if its reindexed cochain complex has the right lifting
property against monomorphic quasi-isomorphisms. -/
lemma isFibrantComplex_iff_rlp (M : ChainComplex A ℤ) :
    IsFibrantComplex A M ↔ (CochainComplex.trivialCofibrations A).rlp
      (0 : (ChainComplex.cochainComplexEquivalence A).functor.obj M ⟶ 0) := by
  let e := ChainComplex.cochainComplexEquivalence A
  constructor
  · intro h X Y i hi
    have : Mono i := hi.1
    refine ⟨fun {t b} _ ↦ ?_⟩
    have hq : QuasiIso (e.inverse.map i) := by
      rw [← quasiIso_cochainComplexEquivalence_functor_map_iff]
      exact (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (e.counitIso.app X) (e.counitIso.app Y)
          (e.counitIso.hom.naturality i).symm)).2 hi.2
    obtain ⟨l, hl⟩ := h (e.inverse.map i) inferInstance hq
      (e.inverse.map t ≫ e.unitInv.app M)
    refine ⟨⟨{ l := e.counitIso.inv.app Y ≫ e.functor.map l, fac_left := ?_
               fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩
    have h' := congrArg (fun φ ↦ e.counitIso.inv.app X ≫ e.functor.map φ) hl
    simp only [Functor.map_comp] at h'
    have hi' : i ≫ e.counitIso.inv.app Y = e.counitIso.inv.app X ≫
        e.functor.map (e.inverse.map i) := e.counitIso.inv.naturality i
    have ht : t ≫ e.counitIso.inv.app (e.functor.obj M) = e.counitIso.inv.app X ≫
        e.functor.map (e.inverse.map t) := e.counitIso.inv.naturality t
    rw [reassoc_of% hi', h', ← reassoc_of% ht]
    exact (congrArg (t ≫ ·) (e.counitInv_functor_comp M)).trans (Category.comp_id t)
  · intro h X Y i _ hi a
    have := h (e.functor.map i)
      ⟨inferInstanceAs (Mono _),
        (quasiIso_cochainComplexEquivalence_functor_map_iff i).2 hi⟩
    have sq : CommSq (e.functor.map a) (e.functor.map i) (0 : e.functor.obj M ⟶ 0) 0 :=
      ⟨by simp⟩
    exact ⟨e.fullyFaithfulFunctor.preimage sq.lift,
      e.fullyFaithfulFunctor.map_injective (by simp)⟩

/-- The fibrant chain complexes are those that become K-injective complexes of injective objects
when reindexed. -/
lemma isFibrantComplex_iff_isKInjective (M : ChainComplex A ℤ) :
    IsFibrantComplex A M ↔
      ((ChainComplex.cochainComplexEquivalence A).functor.obj M).IsKInjective ∧
        ∀ n, Injective (((ChainComplex.cochainComplexEquivalence A).functor.obj M).X n) :=
  (isFibrantComplex_iff_rlp M).trans (CochainComplex.rlp_zero_iff_isKInjective _)

variable (A) [IsGrothendieckAbelian.{w} A]

/-- In a Grothendieck abelian category every chain complex has a functorial monomorphic
quasi-isomorphism into a fibrant one. -/
theorem exists_functorial_fibrant_replacement :
    ∃ (R : ChainComplex A ℤ ⥤ (IsFibrantComplex A).FullSubcategory)
      (η : 𝟭 _ ⟶ R ⋙ (IsFibrantComplex A).ι), ∀ M, Mono (η.app M) ∧ QuasiIso (η.app M) := by
  let e := ChainComplex.cochainComplexEquivalence A
  obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{w} A
  have hfib (M : ChainComplex A ℤ) : IsFibrantComplex A (e.inverse.obj (R.obj (e.functor.obj M))) :=
    (isFibrantComplex_iff_rlp _).2 ((MorphismProperty.arrow_mk_iso_iff _
      (Arrow.isoMk (e.counitIso.app _) (Iso.refl _) ((isZero_zero _).eq_of_tgt _ _))).2
      ((CochainComplex.rlp_zero_iff_isKInjective _).2 (hR _).2.2))
  refine ⟨ObjectProperty.lift _ (e.functor ⋙ R ⋙ e.inverse) hfib,
    { app := fun M ↦ e.unit.app M ≫ e.inverse.map (η.app (e.functor.obj M))
      naturality := fun M N f ↦ ?_ }, fun M ↦ ⟨?_, ?_⟩⟩
  · simp only [Functor.id_map, Functor.comp_map, ObjectProperty.lift_map, Category.assoc]
    have h₁ : f ≫ e.unit.app N = e.unit.app M ≫ e.inverse.map (e.functor.map f) :=
      e.unit.naturality f
    have h₂ : e.functor.map f ≫ η.app (e.functor.obj N) =
        η.app (e.functor.obj M) ≫ R.map (e.functor.map f) := η.naturality _
    rw [reassoc_of% h₁, ← Functor.map_comp, h₂, Functor.map_comp]
    rfl
  · have := (hR (e.functor.obj M)).1
    exact mono_comp _ _
  · rw [← quasiIso_cochainComplexEquivalence_functor_map_iff, Functor.map_comp]
    have : QuasiIso (η.app (e.functor.obj M)) := (hR (e.functor.obj M)).2.1
    have : QuasiIso (e.functor.map (e.inverse.map (η.app (e.functor.obj M)))) :=
      (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (e.counitIso.app _) (e.counitIso.app _)
          (e.counitIso.hom.naturality _).symm)).2 this
    infer_instance

/-- A localisation of the nerve of the fibrant complexes at quasi-isomorphisms extends to a
localisation of the nerve of all chain complexes at quasi-isomorphisms, which restricts to it up
to natural equivalence. -/
theorem exists_isLocalization_chainComplex {D : SSet.{max u v}} [Quasicategory D]
    {loc : nerve (IsFibrantComplex A).FullSubcategory ⟶ D}
    (hloc : IsLocalizationAt
      (nerveEdges ((HomologicalComplex.quasiIso A (ComplexShape.down ℤ)).inverseImage
        (IsFibrantComplex A).ι)) loc) :
    ∃ q : nerve (ChainComplex A ℤ) ⟶ D,
      IsLocalization q
        {e | HomologicalComplex.quasiIso A (ComplexShape.down ℤ)
          (e : ComposableArrows (ChainComplex A ℤ) 1).hom} ∧
      NatEquiv loc (nerveMap (IsFibrantComplex A).ι ≫ q) := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  have hr : ∀ ⦃X Y : ChainComplex A ℤ⦄ (f : X ⟶ Y), QuasiIso f →
      QuasiIso (R.map f).hom := fun X Y f _ ↦ by
    have := (hη X).2
    have := (hη Y).2
    have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
    have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
    exact quasiIso_of_comp_left (η.app X) _
  let β : 𝟭 (IsFibrantComplex A).FullSubcategory ⟶ (IsFibrantComplex A).ι ⋙ R :=
    { app := fun X ↦ ObjectProperty.homMk (η.app X.obj)
      naturality := fun X Y f ↦ by ext : 1; exact η.naturality f.hom }
  refine ⟨nerveMap R ≫ loc, isLocalization_of_isLocalizationAt_mem ?_, ?_⟩
  · exact isLocalizationAt_nerveMap_comp_of_deformation hloc R (IsFibrantComplex A).ι
      hr (fun _ _ _ h ↦ h) η (fun M ↦ (hη M).2) β (fun X ↦ (hη X.obj).2)
  · rw [← Category.assoc]
    have h := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1 β (fun X ↦ (hη X.obj).2)
    exact h

end InfinityCat
