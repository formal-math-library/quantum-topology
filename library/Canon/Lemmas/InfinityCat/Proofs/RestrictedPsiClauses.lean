import Canon.InfinityCat.PrL
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.RestrictedPsi
import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Proofs.LocalizingClosure
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.ClosureStable
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# A functor restricted to the colimit closure of compact objects

Let `F : C ⟶ D` preserve small colimits between cocomplete stable quasicategories with
triangulated homotopy categories, let `G` be a small set of compact objects of `C` closed under
shifts and let `a` be an object of its colimit closure from whose shifts `F` is bijective on
classes of maps into the closure, the images of the shifts detecting zero objects of `D`.  For a
t-structure on `D` the objects of the closure with connective image are then the connective part
of a t-structure and `F` is an equivalence on the coconnective parts; if the shifts of `a` detect
zero objects of the closure as well, `F` is an equivalence on it.

For ind-coherent sheaves with prescribed singular support this is Arinkin–Gaitsgory,
Proposition 4.3.5 and Corollary 4.3.6, with the structure sheaf for `a`.

## Main results

* `InfinityCat.Generation.closure_tStructure`: the t-structure and the coconnective parts.
* `InfinityCat.Generation.closure_isEquivalence`: the equivalence.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityFoundations
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace InfinityCat.Generation

variable {C D : SSet.QCat.{u}} [UnivLE.{w, u}]
  [HasShift (hoFunctor.obj C.obj) ℤ]
  [Preadditive (hoFunctor.obj C.obj)]
  [HasZeroObject (hoFunctor.obj C.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj C.obj)]
  [CategoryTheory.IsTriangulated (hoFunctor.obj C.obj)]
  [LocallySmall.{w} (hoFunctor.obj C.obj)]
  [HasCoproducts.{w} (hoFunctor.obj C.obj)]
  [HasShift (hoFunctor.obj D.obj) ℤ]
  [Preadditive (hoFunctor.obj D.obj)]
  [HasZeroObject (hoFunctor.obj D.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj D.obj)]
  [LocallySmall.{w} (hoFunctor.obj D.obj)]
  (φ : SuspensionIso C.obj (shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj C.obj), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (ψ : SuspensionIso D.obj (shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)))
  (hdist' : ∀ T : Triangle (hoFunctor.obj D.obj), T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
  (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
  (hcC : SSet.IsCocomplete.{w} C.obj) (F : C ⟶ D)
  (hF : SSet.PreservesSmallColimits.{w} F.hom)
  (G : Set (C.obj _⦋0⦌)) [Small.{w} G]
  (hG : ∀ g ∈ G, SSet.IsCardinalCompact Cardinal.aleph0.{w} g)
  (hshift : ∀ g ∈ G, ∀ n : ℤ, ∃ g' ∈ G, Nonempty ((hoObj g)⟦n⟧ ≅ hoObj g'))
  {a : C.obj _⦋0⦌} (ha : a ∈ smallColimitClosure.{w} C.obj G)
  (hbij : ∀ (n : ℤ) (x : C.obj _⦋0⦌), x ∈ smallColimitClosure.{w} C.obj G →
    Function.Bijective
      ((hoFunctor.map F.hom).toFunctor.map : ((hoObj a)⟦n⟧ ⟶ hoObj x) → _))
  (hdet : ∀ Z, (∀ (n : ℤ) (f : (hoFunctor.map F.hom).toFunctor.obj ((hoObj a)⟦n⟧) ⟶ Z),
    f = 0) → IsZero Z)

omit [HasShift (hoFunctor.obj D.obj) ℤ] [Preadditive (hoFunctor.obj D.obj)]
  [HasZeroObject (hoFunctor.obj D.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj D.obj)] [LocallySmall.{w} (hoFunctor.obj D.obj)] in
include hdist hC hcC hG hshift in
/-- On homotopy classes, the closure is the localizing subcategory that `G` generates, compatibly
with the functor. -/
theorem exists_equivalence_localizing :
    ∃ E : hoFunctor.obj (fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G) : SSet.{u}) ⥤
        (localizing (generatorFamily.{w} G)).FullSubcategory,
      E.IsEquivalence ∧
      Nonempty (E ⋙ (localizing (generatorFamily.{w} G)).ι ⋙ (hoFunctor.map F.hom).toFunctor ≅
        (hoFunctor.map ((fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G)).ι ≫
          F.hom)).toFunctor) := by
  have : Quasicategory C.obj := C.property
  let sup := fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G)
  have heq := smallColimitClosure_eq_localizing φ hdist hC hcC G hG hshift
  let I : hoFunctor.obj (sup : SSet.{u}) ⥤ hoFunctor.obj C.obj :=
    mapHomotopyCategory ((truncation 2).map sup.ι)
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  let L := localizing (generatorFamily.{w} G)
  have hI : ∀ X, L (I.obj X) := fun X =>
    (heq ▸ (vertex_mem_fullSubcomplex_iff _).1 X.as.as.2 : X.as.as.1 ∈ {x | L (hoObj x)})
  let E := L.lift I hI
  have : E.Full := Functor.Full.of_comp_faithful_iso (L.liftCompιIso I hI)
  have : E.Faithful := Functor.Faithful.of_comp_iso (L.liftCompιIso I hI)
  refine ⟨E, { essSurj := ⟨fun Y => ⟨Truncated.HomotopyCategory.mk ⟨Y.obj.as.as,
      (vertex_mem_fullSubcomplex_iff _).2 ((congrArg (Y.obj.as.as ∈ ·) heq).mpr Y.property)⟩,
        ⟨L.isoMk (Iso.refl _)⟩⟩⟩ }, ⟨?_⟩⟩
  refine (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (L.liftCompιIso I hI) _ ≪≫
    eqToIso ?_
  rw [Functor.map_comp]
  rfl

omit [UnivLE.{w, u}] [HasZeroObject (hoFunctor.obj C.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C.obj) n).Additive] [Pretriangulated (hoFunctor.obj C.obj)]
  [CategoryTheory.IsTriangulated (hoFunctor.obj C.obj)] [LocallySmall.{w} (hoFunctor.obj C.obj)]
  [HasCoproducts.{w} (hoFunctor.obj C.obj)] [HasShift (hoFunctor.obj D.obj) ℤ]
  [Preadditive (hoFunctor.obj D.obj)] [HasZeroObject (hoFunctor.obj D.obj)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj D.obj) n).Additive]
  [Pretriangulated (hoFunctor.obj D.obj)] [LocallySmall.{w} (hoFunctor.obj D.obj)]
  [Preadditive (hoFunctor.obj C.obj)] [Small.{w} G] in
include φ hC hcC hF hshift in
/-- The closure is stable and cocomplete and the functor preserves small colimits on it. -/
theorem closure_setting :
    IsStableCategory (fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G) : SSet.{u}) ∧
    SSet.IsCocomplete.{w}
      (fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G) : SSet.{u}) ∧
    SSet.PreservesSmallColimits.{w}
      ((fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G)).ι ≫ F.hom) := by
  have : Quasicategory C.obj := C.property
  have hclosed := isClosedUnderSmallColimits_smallColimitClosure.{w} (C := C.obj) (G := G)
  refine ⟨isStableCategory_fullSubcomplex hC fun g hg => ?_, fun K hK p =>
    let ⟨c, hc', _⟩ := hclosed.exists_isColimitCocone hcC K hK p
    ⟨c, hc'⟩, PresentableObj.preservesSmallColimits_comp
      (hclosed.preservesSmallColimits_ι hcC) hF⟩
  obtain ⟨t, ht, ⟨e⟩⟩ := hshift g hg (-1)
  obtain ⟨y, hy⟩ := exists_isSuspension hC t
  obtain ⟨e'⟩ := nonempty_shift_iso_of_isSuspension φ hy
  obtain ⟨S, hS, h₀, h₁⟩ := hy
  refine ⟨homOfVertex S, by rwa [diagramVertex_homOfVertex_eq],
    Set.mem_of_eq_of_mem h₀ (subset_smallColimitClosure ht), ⟨?_⟩⟩
  exact eqToIso (congrArg hoObj h₁) ≪≫ e'.symm ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso e.symm ≪≫
      (shiftFunctorCompIsoId (hoFunctor.obj C.obj) (-1 : ℤ) 1 (by omega)).app (hoObj g)

include hdist hdist' hC hD hcC hF hG hshift ha hbij hdet in
/-- **The t-structure on the closure.**  The objects with connective image are the connective
part of a t-structure, and the functor is an equivalence on the coconnective parts. -/
theorem closure_tStructure (t : TStructure (hoFunctor.obj D.obj)) :
    let sup := fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G)
    let P := {x : (sup : SSet.{u}) _⦋0⦌ | t.le 0 (hoObj ((sup.ι ≫ F.hom).app _ x))}
    let Q := rightOrthogonal (sup : SSet.{u}) P
    IsTStructure (sup : SSet.{u}) P Q ∧
      IsEquivalenceBetween (sup.ι ≫ F.hom) Q {y | t.ge 0 (hoObj y)} := by
  intro sup P Q
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  have hN : Quasicategory (sup : SSet.{u}) :=
    quasicategory_fullSubcomplex (X := C.obj) (smallColimitClosure.{w} C.obj G)
  obtain ⟨hS, hcS, hFS⟩ := closure_setting φ hC hcC F hF G hshift
  have hFS' := (preservesSmallColimits_iff _).1 hFS
  have hF' := (preservesSmallColimits_iff F.hom).1 hF
  -- the homotopy category of the closure
  let := hoPreadditive hS
  let := suspensionHasShift hS
  have := hasZeroObject_hoFunctor hS.exists_zero
  have := fun n => additive_shiftFunctor_hoFunctor hS n
  let φ' := suspensionShiftIso hS
  let := cofiberPretriangulated hS φ'
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero φ ψ
    hC.exists_zero (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) hdist hdist'
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hFS hD.exists_zero φ' ψ
    hS.exists_zero (hasColimitsOfShape_of_isCocomplete hcS fun _ => inferInstance)
    (fun _ => Iff.rfl) hdist'
  have : ∀ J : Type w,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F.hom).toFunctor :=
    DiscreteDiagram.preservesCoproducts F.hom hcC fun S _ =>
      hF' _ fun _ => small_map (β := S) (Equiv.refl _)
  -- the right adjoint
  have haL : localizing (generatorFamily.{w} G) (hoObj a) :=
    (smallColimitClosure_eq_localizing φ hdist hC hcC G hG hshift ▸ ha :
      a ∈ {x | localizing (generatorFamily.{w} G) (hoObj x)})
  obtain ⟨R, adjL, _, _, _⟩ := RestrictedPsi.exists_rightAdjoint
    (hoFunctor.map F.hom).toFunctor (generatorFamily.{w} G)
    (factorsFiniteSums_generatorFamily hcC G hG) haL
    (fun n X hX => hbij n X.as.as
      ((congrArg (X.as.as ∈ ·) (smallColimitClosure_eq_localizing φ hdist hC hcC G hG hshift)).mpr
        hX)) hdet
  obtain ⟨E, _, ⟨e⟩⟩ := exists_equivalence_localizing φ hdist hC hcC F G hG hshift
  let adj₀ := (E.asEquivalence.toAdjunction.comp adjL).ofNatIsoLeft e
  let FS : (⟨sup, hN⟩ : SSet.QCat.{u}) ⟶ D := InducedCategory.homMk (sup.ι ≫ F.hom)
  have : (mapHomotopyCategory ((truncation 2).map FS.hom)).IsLeftAdjoint := adj₀.isLeftAdjoint
  obtain ⟨G', ⟨adj⟩⟩ := exists_adjunction_of_isLeftAdjoint FS
    (fun n => hasColimitsOfShape_of_isCocomplete hcS fun _ => inferInstance)
    (fun n => hFS' _ fun _ => inferInstance)
  let adjh : (hoFunctor.map (sup.ι ≫ F.hom)).toFunctor ⊣ _ := adj.homotopyCategoryAdjunction
  let i := adj₀.rightAdjointUniq adjh
  have := Functor.Full.of_iso i
  have := Functor.Faithful.of_iso i
  have : IsIso adjh.counit := adjh.counit_isIso_of_R_fully_faithful
  let tS := t.comap adjh
  have hQ : Q = {x : (sup : SSet.{u}) _⦋0⦌ | tS.ge 0 (hoObj x)} :=
    rightOrthogonal_le_eq φ' hS tS
  rw [hQ]
  refine ⟨isTStructure_of_homotopy φ' hS tS fun _ => Iff.rfl,
    adj.exists_isEquivalence_restrict _ _ (fun x hx => ((t.comap_ge_iff adjh _ 0).1 hx).1)
      (fun y hy => t.comap_ge_obj adjh hy) (fun x hx => ?_) (fun y hy => ?_)⟩
  · exact isInvertibleEdge_of_edge_eq
      (f := TwoCells.componentEdge (f := 𝟙 _) (g := FS ≫ G') adj.unit adj.ι₀_unit adj.ι₁_unit x)
      rfl ((isInvertibleEdge_iff_isIso_class _).2 ((t.comap_ge_iff adjh _ 0).1 hx).2)
  · exact isInvertibleEdge_of_edge_eq
      (f := TwoCells.componentEdge (f := G' ≫ FS) (g := 𝟙 D) adj.counit adj.ι₀_counit
        adj.ι₁_counit y)
      rfl ((isInvertibleEdge_iff_isIso_class _).2
        (inferInstanceAs (IsIso (adjh.counit.app (hoObj y)))))

include hdist hdist' hC hD hcC hF hG hshift ha hbij hdet in
/-- **The equivalence.**  If the shifts of `a` detect zero objects of the closure, the functor is
an equivalence on it. -/
theorem closure_isEquivalence
    (hadet : ∀ x ∈ smallColimitClosure.{w} C.obj G,
      (∀ (n : ℤ) (f : (hoObj a)⟦n⟧ ⟶ hoObj x), f = 0) → IsZero (hoObj x)) :
    IsEquivalence ((fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G)).ι ≫ F.hom) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  let sup := fullSubcomplex C.obj (smallColimitClosure.{w} C.obj G)
  have hN : Quasicategory (sup : SSet.{u}) :=
    quasicategory_fullSubcomplex (X := C.obj) (smallColimitClosure.{w} C.obj G)
  obtain ⟨-, hcS, hFS⟩ := closure_setting φ hC hcC F hF G hshift
  have hFS' := (preservesSmallColimits_iff _).1 hFS
  have hF' := (preservesSmallColimits_iff F.hom).1 hF
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hF hD.exists_zero φ ψ
    hC.exists_zero (hasColimitsOfShape_of_isCocomplete hcC fun _ => inferInstance) hdist hdist'
  have : ∀ J : Type w,
      Limits.PreservesColimitsOfShape (Discrete J) (hoFunctor.map F.hom).toFunctor :=
    DiscreteDiagram.preservesCoproducts F.hom hcC fun S _ =>
      hF' _ fun _ => small_map (β := S) (Equiv.refl _)
  have heq := smallColimitClosure_eq_localizing φ hdist hC hcC G hG hshift
  have haL : localizing (generatorFamily.{w} G) (hoObj a) :=
    (heq ▸ ha : a ∈ {x | localizing (generatorFamily.{w} G) (hoObj x)})
  have := RestrictedPsi.isEquivalence
    (hoFunctor.map F.hom).toFunctor (generatorFamily.{w} G)
    (factorsFiniteSums_generatorFamily hcC G hG) haL
    (fun n X hX => hbij n X.as.as ((congrArg (X.as.as ∈ ·) heq).mpr hX)) hdet
    (fun X hX => hadet X.as.as ((congrArg (X.as.as ∈ ·) heq).mpr hX))
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_equivalence_localizing φ hdist hC hcC F G hG hshift
  have hEΨ := @Functor.isEquivalence_trans _ _ _ _ _ _ E _ hE this
  exact isEquivalence_of_homotopyCategory (C := ⟨sup, hN⟩) (D := D)
    (InducedCategory.homMk (sup.ι ≫ F.hom))
    (fun n => hasColimitsOfShape_of_isCocomplete hcS fun _ => inferInstance)
    (fun n => hFS' _ fun _ => inferInstance) (@Functor.isEquivalence_of_iso _ _ _ _ _ _ e hEΨ)

end InfinityCat.Generation

end
