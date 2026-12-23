import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.Proofs.ClosureGenerators
import Canon.Lemmas.InfinityCat.Proofs.LocalizingClosure
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.ClosureStable
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact

/-!
# Coreflection onto the colimit closure of compact objects

Let `C` be a cocomplete locally small stable infinity-category with triangulated homotopy
category and a small detecting set of compact objects, and let `G` be a small set of compact
objects closed under shifts.  The inclusion of the small colimit closure of `G` has a right
adjoint, which preserves small colimits.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1 and Corollary 1.4.4.2.

## Main results

* `InfinityCat.Generation.exists_rightAdjoint_smallColimitClosure`: the right adjoint.
-/

universe w u

open CategoryTheory Limits Pretriangulated Triangulated CompactThick MonoidalCategory
  CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
open SSet.Truncated (mapHomotopyCategory)

namespace InfinityCat.Generation

variable {C : SSet.{u}} [UnivLE.{w, u}] [HasShift (hoFunctor.obj C) ℤ]
  [Preadditive (hoFunctor.obj C)] [HasZeroObject (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] [CategoryTheory.IsTriangulated (hoFunctor.obj C)]
  [HasCoproducts.{w} (hoFunctor.obj C)] [LocallySmall.{w} (hoFunctor.obj C)]

/-- **The coreflection.**  The inclusion of the small colimit closure of compact objects closed
under shifts has a right adjoint preserving small colimits. -/
theorem exists_rightAdjoint_smallColimitClosure
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hC : IsStableCategory C) (hc : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (T : Set (C _⦋0⦌)) [Small.{w} T]
    (hT : ∀ t ∈ T, SSet.IsCardinalCompact Cardinal.aleph0.{w} t) (hTdet : DetectsInvertible T)
    (G : Set (C _⦋0⦌)) [Small.{w} G]
    (hG : ∀ g ∈ G, SSet.IsCardinalCompact Cardinal.aleph0.{w} g)
    (hshift : ∀ g ∈ G, ∀ n : ℤ, ∃ g' ∈ G, Nonempty ((hoObj g)⟦n⟧ ≅ hoObj g')) :
    let sup := fullSubcomplex C (smallColimitClosure.{w} C G)
    ∃ (hN : Quasicategory (sup : SSet.{u})) (hQ : Quasicategory C) (R : C ⟶ sup),
      Nonempty (InfinityCat.Adjunction (C := ⟨sup, hN⟩) (D := ⟨C, hQ⟩)
        (InducedCategory.homMk sup.ι) (InducedCategory.homMk R)) ∧
      SSet.PreservesSmallColimits.{w} R := by
  intro sup
  have hQ := hC.quasicategory
  have hN := quasicategory_fullSubcomplex (X := C) (smallColimitClosure.{w} C G)
  have hclosed := isClosedUnderSmallColimits_smallColimitClosure.{w} (C := C) (G := G)
  have heq := smallColimitClosure_eq_localizing φ hdist hC hc G hG hshift
  have hcs : SSet.IsCocomplete.{w} (sup : SSet.{u}) := fun K hK p =>
    let ⟨c, hc', _⟩ := hclosed.exists_isColimitCocone hc K hK p
    ⟨c, hc'⟩
  have hι := (preservesSmallColimits_iff sup.ι).1 (hclosed.preservesSmallColimits_ι hc)
  -- the adjoint on homotopy categories
  let I : hoFunctor.obj (sup : SSet.{u}) ⥤ hoFunctor.obj C :=
    mapHomotopyCategory ((truncation 2).map sup.ι)
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  let L := localizing (generatorFamily.{w} G)
  have hI : ∀ X, L (I.obj X) := fun X =>
    (heq ▸ (vertex_mem_fullSubcomplex_iff _).1 X.as.as.2 : X.as.as.1 ∈ {x | L (hoObj x)})
  let E := L.lift I hI
  have : E.Full := Functor.Full.of_comp_faithful_iso (L.liftCompιIso I hI)
  have : E.Faithful := Functor.Faithful.of_comp_iso (L.liftCompιIso I hI)
  have : E.IsEquivalence :=
    { essSurj := ⟨fun Y => ⟨Truncated.HomotopyCategory.mk ⟨Y.obj.as.as,
        (vertex_mem_fullSubcomplex_iff _).2
        ((congrArg (Y.obj.as.as ∈ ·) heq).mpr Y.property)⟩,
          ⟨L.isoMk (Iso.refl _)⟩⟩⟩ }
  have := isLeftAdjoint_localizing_ι (generatorFamily.{w} G)
    (factorsFiniteSums_generatorFamily hc G hG)
  have : I.IsLeftAdjoint :=
    ⟨_, ⟨(Adjunction.ofIsLeftAdjoint (E ⋙ L.ι)).ofNatIsoLeft (L.liftCompιIso I hI)⟩⟩
  let F : (⟨sup, hN⟩ : SSet.QCat.{u}) ⟶ ⟨C, hQ⟩ := InducedCategory.homMk sup.ι
  have : (mapHomotopyCategory ((truncation 2).map F.hom)).IsLeftAdjoint :=
    ‹I.IsLeftAdjoint›
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_of_isLeftAdjoint F
    (fun n => hasColimitsOfShape_of_isCocomplete hcs fun _ => inferInstance)
    (fun n => hι _ fun _ => inferInstance)
  refine ⟨hN, hQ, R.hom, ⟨adj⟩, ?_⟩
  -- the adjoint preserves colimits
  have hsup : IsStableCategory (sup : SSet.{u}) :=
    isStableCategory_fullSubcomplex hC fun g hg => by
      obtain ⟨t, ht, ⟨e⟩⟩ := hshift g hg (-1)
      obtain ⟨y, hy⟩ := exists_isSuspension hC t
      obtain ⟨e'⟩ := nonempty_shift_iso_of_isSuspension φ hy
      obtain ⟨F, hF, h₀, h₁⟩ := hy
      refine ⟨homOfVertex F, by rwa [diagramVertex_homOfVertex_eq],
        Set.mem_of_eq_of_mem h₀ (subset_smallColimitClosure ht), ⟨?_⟩⟩
      exact eqToIso (congrArg hoObj h₁) ≪≫ e'.symm ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso e.symm ≪≫
          (shiftFunctorCompIsoId (hoFunctor.obj C) (-1 : ℤ) 1 (by omega)).app (hoObj g)
  exact adj.preservesSmallColimits_of_detectsInvertible hsup hC hcs hc
    (exists_small_homSpace_fullSubcomplex hloc) hloc
    (S := {x | x.1 ∈ G}) (fun x hx => hclosed.isCardinalCompact hc x (hG _ hx))
    (fun x hx => hG _ hx) detectsInvertible_fullSubcomplex T hT hTdet

end InfinityCat.Generation
