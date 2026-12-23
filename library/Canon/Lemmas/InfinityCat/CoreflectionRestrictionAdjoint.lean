import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.FullyFaithfulOntoFull

/-!
# Left adjoints from a coreflective subcategory

If the inclusion of a full subcategory `T` of `C` has a right adjoint and a functor `G : C ⟶ D`
restricts to an equivalence on `T` and inverts the counit, then `G` is, up to equivalence, the
coreflection onto `T`: it has a fully faithful left adjoint, with essential image `T` when that
is closed under equivalence.

## Main results

* `InfinityCat.exists_adjunction_isFullyFaithful_of_coreflection`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A composite of fully faithful functors of quasicategories is fully faithful. -/
theorem isFullyFaithful_comp_of_quasicategory {A B E : SSet.{u}} [Quasicategory A]
    [Quasicategory B] [Quasicategory E] {f : A ⟶ B} {g : B ⟶ E} (hf : IsFullyFaithful f)
    (hg : IsFullyFaithful g) : IsFullyFaithful (f ≫ g) := isFullyFaithful_iff.2 fun x y => by
  obtain ⟨p, hp₁, hp₂⟩ := (MapSpace.isHomotopyEquivalence_iff _).1 (isFullyFaithful_iff.1 hf x y)
  obtain ⟨r, hr₁, hr₂⟩ :=
    (MapSpace.isHomotopyEquivalence_iff _).1 (isFullyFaithful_iff.1 hg (f.app _ x) (f.app _ y))
  have key : mapSpaceMap (f ≫ g) x y = mapSpaceMap f x y ≫ mapSpaceMap g _ _ := by
    have hfg := arrows_comp_mapSpaceMap (f ≫ g) (𝟙 (A.mapSpace x y))
    have hf' := arrows_comp_mapSpaceMap f (𝟙 (A.mapSpace x y))
    simp only [Category.id_comp] at hfg hf'
    refine mapSpace.hom_ext (hfg.trans ?_)
    exact (Category.assoc _ f g).symm.trans ((congrArg (· ≫ g) hf').symm.trans
      (arrows_comp_mapSpaceMap g (mapSpaceMap f x y)).symm)
  rw [key]
  refine (MapSpace.isHomotopyEquivalence_iff _).2 ⟨r ≫ p, ?_, ?_⟩
  · have h := MapSpace.cls_comp_eq (MapSpace.comp_cls_eq hr₁ (mapSpaceMap f x y)) p
    simp only [Category.assoc, Category.comp_id] at h ⊢
    exact h.trans hp₁
  · have h := MapSpace.cls_comp_eq (MapSpace.comp_cls_eq hp₂ r) (mapSpaceMap g _ _)
    simp only [Category.assoc, Category.comp_id] at h ⊢
    exact h.trans hr₂

/-- The inclusion of a full simplicial subset of a quasicategory is fully faithful. -/
theorem isFullyFaithful_fullSubcomplex_ι {X : SSet.{u}} [Quasicategory X] (P : Set (X _⦋0⦌)) :
    IsFullyFaithful (fullSubcomplex X P).ι :=
  isFullyFaithful_of_lifting (F := (fullSubcomplex X P).ι) (𝟙 _) (Category.id_comp _)
    fun _ _ => inferInstance

attribute [local instance] TwoCells.homCategoryQCat

/-- **Left adjoints from coreflective subcategories.**  A functor that is an equivalence on a
coreflective full subcategory closed under equivalence and inverts the counit of the coreflection
has a fully faithful left adjoint whose essential image is that subcategory. -/
theorem exists_adjunction_isFullyFaithful_of_coreflection {C D : SSet.QCat.{u}} (G : C ⟶ D)
    (T : Set (C.obj _⦋0⦌)) {P : C ⟶ fullQCat C T} (adj : Adjunction (fullQCatι C T) P)
    (hE : IsEquivalence ((fullSubcomplex C.obj T).ι ≫ G.hom))
    (hε : IsInvertibleTransformation (adj.counit ≫ G.hom))
    (hT : ∀ {a b : C.obj _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → a ∈ T → b ∈ T) :
    ∃ L : D ⟶ C, Nonempty (Adjunction L G) ∧ IsFullyFaithful L.hom ∧
      essentialImage L.hom = fullSubcomplex C.obj T := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have : Quasicategory (fullQCat C T).obj := (fullQCat C T).property
  let i := fullQCatι C T
  obtain ⟨Ψ, ⟨aE⟩, ⟨a⟩, ⟨η⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := i ≫ G) hE
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory i P).1 ⟨adj⟩
  have hi : Nonempty (P ≫ i ≫ G ≅ G) := by
    have h₀ : ι₀ ≫ adj.counit ≫ G.hom = (P ≫ i ≫ G).hom := by
      rw [← Category.assoc, adj.ι₀_counit, Category.assoc]
      rfl
    have h₁ : ι₁ ≫ adj.counit ≫ G.hom = G.hom := by
      rw [← Category.assoc, adj.ι₁_counit, Category.id_comp]
    exact nonempty_iso_of_areNaturallyEquivalent ⟨_, h₀, h₁, hε⟩
  obtain ⟨e⟩ := hi
  obtain ⟨c⟩ := (a.comp b).nonempty_of_isoRight e
  obtain ⟨w, w₀, w₁, hw⟩ := TwoCells.exists_twoCell_eq η.hom
  have : IsIso (TwoCells.twoCell w w₀ w₁) := by rw [hw]; exact Iso.isIso_hom η
  have hwinv := TwoCells.isInvertibleTransformation_of_isIso_twoCell w w₀ w₁
  refine ⟨Ψ ≫ i, (Adjunction.nonempty_iff_bicategory _ G).2 ⟨c⟩, ?_, ?_⟩
  · have hne : AreNaturallyEquivalent (𝟙 (fullQCat C T).obj) ((i ≫ G).hom ≫ Ψ.hom) :=
      ⟨w, w₀, w₁, hwinv⟩
    have hΨ : IsEquivalence Ψ.hom := IsEquivalence.of_comp_left hE
      ((isEquivalence_of_isIso (𝟙 (fullQCat C T).obj)).of_areNaturallyEquivalent hne)
    obtain ⟨aΨ⟩ := (Adjunction.nonempty_iff_bicategory (i ≫ G) Ψ).2 ⟨aE⟩
    have : (HoCat.functor Ψ).IsEquivalence := isEquivalence_hoFunctor_map hΨ
    exact isFullyFaithful_comp_of_quasicategory
      (aΨ.isFullyFaithful_of_fullyFaithful (.ofFullyFaithful (HoCat.functor Ψ)))
      (isFullyFaithful_fullSubcomplex_ι T)
  · refine congrArg (fullSubcomplex C.obj) (Set.ext fun x => ⟨fun ⟨d, f, hf⟩ => ?_, fun hx => ?_⟩)
    · exact hT f hf ((vertex_mem_fullSubcomplex_iff _).1 (Ψ.hom.app _ d).2)
    · let t : (fullQCat C T).obj _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
      obtain ⟨v, v₀, v₁, hv⟩ := TwoCells.exists_twoCell_eq η.inv
      have : IsIso (TwoCells.twoCell v v₀ v₁) := by rw [hv]; exact Iso.isIso_inv η
      have hg : IsInvertibleEdge (TwoCells.componentEdge v v₀ v₁ t) := by
        exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
          (TwoCells.isInvertibleTransformation_of_isIso_twoCell v v₀ v₁ t)
      exact ⟨(i ≫ G).hom.app _ t, _, hg.map i.hom⟩

end InfinityCat
