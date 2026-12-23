import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.InfinityCat.DiagramRectification.SectionsUnit
import Canon.Lemmas.InfinityCat.LeftFibrationPowers
import Canon.Lemmas.InfinityCat.ReplacementAdjunction
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Rectification: diagrams of Kan complexes against left fibrations

The sections of diagrams of Kan complexes on `I` and the Kan replacement of the diagram of points
over the objects over each object are inverse up to natural weak equivalences.  So left fibrations
over the nerve of `I` and strict diagrams have the same localisations at fibrewise and objectwise
weak equivalences, also after restriction to a class closed under them.

See more: Lurie, *Higher topos theory*, Proposition 3.2.5.18 and its consequences.

## Main definitions and results

* `InfinityCat.DiagramRectification.objectwiseHomotopyEquivalences`
* `InfinityCat.DiagramRectification.restrictSections`
* `InfinityCat.DiagramRectification.isLocalizationAt_nerveMap_restrictSections`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open InfinityCat.LeftStraighten

noncomputable section

namespace InfinityCat.DiagramRectification

variable {I : Type u} [SmallCategory I]

/-- The maps of diagrams of Kan complexes that are homotopy equivalences at every object. -/
def objectwiseHomotopyEquivalences : MorphismProperty (I ⥤ InfinityCat.Kan.{u}) := fun _ _ φ =>
  ∀ a, InfinityCat.IsHomotopyEquivalence (φ.app a).hom

/-- Homotopy equivalences at every object are weak equivalences at every object. -/
theorem objectwiseHomotopyEquivalences_iff {F G : I ⥤ InfinityCat.Kan.{u}} (φ : F ⟶ G) :
    objectwiseHomotopyEquivalences φ ↔ ∀ a, HigherCat.IsWeakEquivalence (φ.app a).hom := by
  refine forall_congr' fun a => ⟨fun h => h.isWeakEquivalence, fun h => ?_⟩
  have := (F.obj a).property
  have := (G.obj a).property
  exact isHomotopyEquivalence_of_isWeakEquivalence h

/-- The left fibration of sections of a diagram over the nerve of its index category. -/
abbrev sectionsFunctor : (I ⥤ InfinityCat.Kan.{u}) ⥤ SSet.LFib (nerve I : SSet.{u}) :=
  diagramsToLFib (𝟙 (nerve I : SSet.{u}))

/-- Maps of sections are fibrewise weak equivalences exactly when the maps of diagrams are weak
equivalences at every object. -/
theorem fibrewiseWeakEquivalences_sections_iff {F G : I ⥤ InfinityCat.Kan.{u}} (φ : F ⟶ G) :
    SSet.LFib.fibrewiseWeakEquivalences _ (sectionsFunctor.map φ) ↔
      objectwiseHomotopyEquivalences φ := by
  rw [objectwiseHomotopyEquivalences_iff]
  have key : ∀ a : I, HigherCat.IsWeakEquivalence
      (SSet.LFib.fibreMap (sectionsFunctor.map φ) (nerveEquiv.symm a)) ↔
        HigherCat.IsWeakEquivalence (φ.app a).hom := fun a => by
    have := isIso_valueToFibre (kanDiagrams.obj F) a
    have := isIso_valueToFibre (kanDiagrams.obj G) a
    have h := valueToFibre_naturality (kanDiagrams.map φ) a
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · refine HigherCat.IsWeakEquivalence.of_comp_right
        (HigherCat.isWeakEquivalence_of_isIso (valueToFibre (kanDiagrams.obj G) a)) ?_
      exact h ▸ (HigherCat.isWeakEquivalence_of_isIso (valueToFibre _ a)).comp hw
    · refine HigherCat.IsWeakEquivalence.of_comp_left
        (HigherCat.isWeakEquivalence_of_isIso (valueToFibre (kanDiagrams.obj F) a)) ?_
      exact h.symm ▸ HigherCat.IsWeakEquivalence.comp (f := (kanDiagrams.map φ).app a) hw
        (HigherCat.isWeakEquivalence_of_isIso (valueToFibre _ a))
  refine ⟨fun h a => (key a).1 (h _), fun h b => ?_⟩
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective b
  exact (key a).2 (h a)

section Replacement

variable (K : SSet.{u} ⥤ SSet.{u}) (hK : ∀ X, SSet.KanComplex (K.obj X)) (η : 𝟭 SSet.{u} ⟶ K)

/-- The objectwise replacement of a diagram by Kan complexes. -/
def kanValues : (I ⥤ SSet.{u}) ⥤ (I ⥤ InfinityCat.Kan.{u}) where
  obj F := ObjectProperty.lift _ (F ⋙ K) fun _ => hK _
  map φ :=
    { app := fun a => ObjectProperty.homMk (K.map (φ.app a))
      naturality := fun _ _ g => InducedCategory.hom_ext
        ((Functor.whiskerRight φ K).naturality g) }
  map_id F := NatTrans.ext (funext fun a => InducedCategory.hom_ext (K.map_id (F.obj a)))
  map_comp φ ψ := NatTrans.ext (funext fun a =>
    InducedCategory.hom_ext (K.map_comp (φ.app a) (ψ.app a)))

/-- The Kan replacement of the points over the objects over each object. -/
def kanPoints : SSet.LFib (nerve I : SSet.{u}) ⥤ (I ⥤ InfinityCat.Kan.{u}) :=
  ObjectProperty.ι _ ⋙ overPointsFunctor ⋙ kanValues K hK

/-- A diagram of Kan complexes to its replacement. -/
def diagramUnit : 𝟭 (I ⥤ InfinityCat.Kan.{u}) ⟶ kanDiagrams ⋙ kanValues K hK where
  app F :=
    { app := fun a => ObjectProperty.homMk (η.app (F.obj a).obj)
      naturality := fun _ _ g => InducedCategory.hom_ext (η.naturality (F.map g).hom) }
  naturality _ _ φ := NatTrans.ext (funext fun a =>
    InducedCategory.hom_ext (η.naturality (φ.app a).hom))

/-- The points of the sections of a diagram to its replacement. -/
def diagramCounit : sectionsFunctor ⋙ kanPoints K hK ⟶ kanDiagrams (I := I) ⋙ kanValues K hK where
  app F := (kanValues K hK).map (topValueMap (kanDiagrams.obj F))
  naturality F G φ := by
    refine ((kanValues K hK).map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ ((kanValues K hK).map_comp _ _)
    exact congrArg _ (topValueMap_naturality (kanDiagrams.map φ))

/-- A left fibration to the sections of its replaced points. -/
def fibrationUnit :
    𝟭 (SSet.LFib (nerve I : SSet.{u})) ⟶ kanPoints K hK ⋙ sectionsFunctor where
  app X := ObjectProperty.homMk (sectionsUnit X.obj ≫
    diagramObjMap (𝟙 (nerve I : SSet.{u})) (Functor.whiskerLeft (overPoints X.obj) η))
  naturality X Y f := ObjectProperty.hom_ext _ (by
    change f.hom ≫ sectionsUnit Y.obj ≫ diagramObjMap _ _ =
      (sectionsUnit X.obj ≫ diagramObjMap _ _) ≫ diagramObjMap _ _
    rw [← Category.assoc, sectionsUnit_naturality, Category.assoc, Category.assoc]
    refine congrArg (sectionsUnit X.obj ≫ ·) ?_
    refine Over.OverMorphism.ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine congrArg (Sigma.mk p.1) (ChainSection.ext (funext fun k => funext fun θ => ?_))
    exact ConcreteCategory.congr_hom (congr_app
      (η.naturality ((overPointsNat f.hom).app _)) (op k)) (p.2.val k θ))

variable {K hK η} (hη : ∀ X, HigherCat.IsWeakEquivalence (η.app X))

include hη

/-- The unit of a left fibration is a fibrewise weak equivalence. -/
theorem fibrewiseWeakEquivalences_fibrationUnit (X : SSet.LFib (nerve I : SSet.{u})) :
    SSet.LFib.fibrewiseWeakEquivalences _ ((fibrationUnit K hK η).app X) := fun b => by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective b
  have := isIso_valueToFibre ((overPoints X.obj) ⋙ K) a
  let c : (Δ[0] : SSet.{u}) ⟶ nerve I := SSet.const (nerveEquiv.symm a)
  let d := diagramObjMap (𝟙 (nerve I : SSet.{u})) (Functor.whiskerLeft (overPoints X.obj) η)
  have e : pullbackFibreMap (sectionsUnit X.obj ≫ d).left (Over.w _) c =
      pullbackFibreMap (sectionsUnit X.obj).left (Over.w _) c ≫
        pullbackFibreMap d.left (Over.w _) c := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [pullbackFibreMap_fst, Category.assoc, pullbackFibreMap_fst]
    exact (pullbackFibreMap_fst_assoc _ _ c d.left).symm
  have h : pullbackFibreMap (sectionsUnit X.obj ≫ d).left (Over.w _) c =
      fibreIncl X.obj a ≫ η.app _ ≫ valueToFibre (overPoints X.obj ⋙ K) a := by
    rw [e, pullbackFibreMap_sectionsUnit, Category.assoc]
    exact congrArg _ (valueToFibre_naturality (Functor.whiskerLeft (overPoints X.obj) η) a)
  exact (congrArg HigherCat.IsWeakEquivalence h).mpr ((isWeakEquivalence_fibreIncl a X.property).comp
    ((hη _).comp (HigherCat.isWeakEquivalence_of_isIso (valueToFibre _ a))))

/-- The unit of a diagram is a homotopy equivalence at every object. -/
theorem objectwiseHomotopyEquivalences_diagramUnit (F : I ⥤ InfinityCat.Kan.{u}) :
    objectwiseHomotopyEquivalences ((diagramUnit K hK η).app F) :=
  (objectwiseHomotopyEquivalences_iff _).2 fun _ => hη _

/-- Replacement keeps weak equivalences. -/
theorem isWeakEquivalence_replacement_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HigherCat.IsWeakEquivalence f) : HigherCat.IsWeakEquivalence (K.map f) := by
  refine (hη A).of_comp_left ?_
  rw [← η.naturality f]
  exact hf.comp (hη B)

/-- The counit of a diagram is a homotopy equivalence at every object. -/
theorem objectwiseHomotopyEquivalences_diagramCounit (F : I ⥤ InfinityCat.Kan.{u}) :
    objectwiseHomotopyEquivalences ((diagramCounit K hK).app F) :=
  (objectwiseHomotopyEquivalences_iff _).2 fun a => isWeakEquivalence_replacement_map hη
    (isWeakEquivalence_topValueMap _ (sectionsFunctor.obj F).property a)

/-- Replaced points respect fibrewise weak equivalences. -/
theorem objectwiseHomotopyEquivalences_kanPoints_map {X Y : SSet.LFib (nerve I : SSet.{u})}
    {f : X ⟶ Y} (hf : SSet.LFib.fibrewiseWeakEquivalences _ f) :
    objectwiseHomotopyEquivalences ((kanPoints K hK).map f) :=
  (objectwiseHomotopyEquivalences_iff _).2 fun a => isWeakEquivalence_replacement_map hη
    ((isWeakEquivalence_fibreIncl a X.property).of_comp_left
      ((congrArg HigherCat.IsWeakEquivalence (pullbackFibreMap_fibreIncl a f.hom)).mp
        (HigherCat.IsWeakEquivalence.comp (hf (nerveEquiv.symm a))
          (isWeakEquivalence_fibreIncl a Y.property))))

end Replacement

variable (P : ObjectProperty (SSet.LFib (nerve I : SSet.{u})))

/-- The diagrams of Kan complexes whose sections lie in a class. -/
abbrev sectionsIn : ObjectProperty (I ⥤ InfinityCat.Kan.{u}) :=
  P.inverseImage sectionsFunctor

/-- The sections of the diagrams whose sections lie in a class. -/
def restrictSections : (sectionsIn P).FullSubcategory ⥤ P.FullSubcategory :=
  P.lift ((sectionsIn P).ι ⋙ sectionsFunctor) fun F => F.property

variable {P}
  (hP : ∀ ⦃X Y : SSet.LFib (nerve I : SSet.{u})⦄ (f : X ⟶ Y),
    SSet.LFib.fibrewiseWeakEquivalences _ f → (P X ↔ P Y))

include hP

/-- **Rectification**: a localisation of a class of left fibrations at the fibrewise weak
equivalences localises the diagrams with sections in the class at the objectwise homotopy
equivalences. -/
theorem isLocalizationAt_nerveMap_restrictSections {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve P.FullSubcategory ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges
      ((SSet.LFib.fibrewiseWeakEquivalences (nerve I : SSet.{u})).inverseImage P.ι)) loc) :
    IsLocalizationAt (nerveEdges (objectwiseHomotopyEquivalences.inverseImage (sectionsIn P).ι))
      (nerveMap (restrictSections P) ≫ loc) := by
  obtain ⟨K, η, hK, hη⟩ := HigherCat.exists_functor_isWeakEquivalence_kanComplex.{u}
  have hG : ∀ X, P X → sectionsIn P ((kanPoints K hK).obj X) := fun X hX =>
    (hP _ (fibrewiseWeakEquivalences_fibrationUnit hη X)).1 hX
  have hM : ∀ F, sectionsIn P F → sectionsIn P ((kanDiagrams ⋙ kanValues K hK).obj F) :=
    fun F hF => (hP _ ((fibrewiseWeakEquivalences_sections_iff _).2
      (objectwiseHomotopyEquivalences_diagramUnit hη F))).1 hF
  let s : P.FullSubcategory ⥤ (sectionsIn P).FullSubcategory :=
    (sectionsIn P).lift (P.ι ⋙ kanPoints K hK) fun X => hG _ X.property
  let MA : (sectionsIn P).FullSubcategory ⥤ (sectionsIn P).FullSubcategory :=
    (sectionsIn P).lift ((sectionsIn P).ι ⋙ kanDiagrams ⋙ kanValues K hK) fun F =>
      hM _ F.property
  let σA : 𝟭 _ ⟶ MA :=
    { app := fun F => ObjectProperty.homMk ((diagramUnit K hK η).app F.obj)
      naturality := fun F G φ => InducedCategory.hom_ext
        ((diagramUnit K hK η).naturality φ.hom) }
  let τA : restrictSections P ⋙ s ⟶ MA :=
    { app := fun F => ObjectProperty.homMk ((diagramCounit K hK).app F.obj)
      naturality := fun F G φ => InducedCategory.hom_ext
        ((diagramCounit K hK).naturality φ.hom) }
  let σB : 𝟭 P.FullSubcategory ⟶ s ⋙ restrictSections P :=
    { app := fun X => ObjectProperty.homMk ((fibrationUnit K hK η).app X.obj)
      naturality := fun X Y f => InducedCategory.hom_ext
        ((fibrationUnit K hK η).naturality f.hom) }
  refine isLocalizationAt_nerveMap_comp_of_zigzag hloc (restrictSections P) s
    (fun F G φ h => (fibrewiseWeakEquivalences_sections_iff φ.hom).2 h)
    (fun X Y f h => objectwiseHomotopyEquivalences_kanPoints_map (hK := hK) hη h) σA τA
    (fun F => objectwiseHomotopyEquivalences_diagramUnit hη F.obj)
    (fun F => objectwiseHomotopyEquivalences_diagramCounit (hK := hK) hη F.obj) σB (𝟙 _)
    (fun X => fibrewiseWeakEquivalences_fibrationUnit hη X.obj) fun X b => ?_
  change HigherCat.IsWeakEquivalence
    (SSet.LFib.fibreMap (𝟙 (sectionsFunctor.obj ((kanPoints K hK).obj X.obj))) b)
  rw [SSet.LFib.fibreMap_id]
  exact HigherCat.isWeakEquivalence_id _

end InfinityCat.DiagramRectification

end
