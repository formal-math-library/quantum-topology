import Canon.Lemmas.InfinityCat.DiagramRectification.Localization
import Canon.Lemmas.InfinityCat.LeftFibrationCore
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Equivalences of diagrams and of left fibrations

The sections of diagrams of Kan complexes take objectwise homotopy equivalences to invertible maps
of left fibrations, and the nerves of the categories of these are weakly equivalent.

## Main results

* `InfinityCat.DiagramRectification.exists_isWeakEquivalence_nerveMap_sections`
-/

universe u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory InfinityCat

noncomputable section

namespace InfinityCat.DiagramRectification

open CoherentNerve LeftStraighten

variable {I : Type u} [SmallCategory I]

instance isMultiplicative_objectwiseHomotopyEquivalences :
    (objectwiseHomotopyEquivalences (I := I)).IsMultiplicative where
  id_mem _ := (objectwiseHomotopyEquivalences_iff _).2 fun _ => HigherCat.isWeakEquivalence_id _
  comp_mem f g hf hg := by
    rw [objectwiseHomotopyEquivalences_iff] at hf hg ⊢
    exact fun a => (hf a).comp (hg a)

variable (I) in
/-- **Sections are a weak equivalence on the nerves of equivalences**, from diagrams of Kan
complexes to left fibrations. -/
theorem exists_isWeakEquivalence_nerveMap_sections :
    ∃ F : WideSubcategory (objectwiseHomotopyEquivalences (I := I)) ⥤
        (equivalences (SSet.LFib (nerve I : SSet.{u}))).Obj,
      F ⋙ CoherentNerve.underlying (equivalences _).inclusion =
          wideSubcategoryInclusion _ ⋙ sectionsFunctor ∧
        HigherCat.IsWeakEquivalence (nerveMap F) := by
  obtain ⟨K, η, hK, hη⟩ := HigherCat.exists_functor_isWeakEquivalence_kanComplex.{u}
  let W := objectwiseHomotopyEquivalences (I := I)
  let F : WideSubcategory W ⥤ (equivalences (SSet.LFib (nerve I : SSet.{u}))).Obj :=
    { obj := fun X => sectionsFunctor.obj X.obj
      map := fun f => ⟨sectionsFunctor.map f.1, (mem_equivalences_hom_iff _).2
        ((SSet.LFib.isInvertibleEdge_nerveEdge_iff _).2
          ((fibrewiseWeakEquivalences_sections_iff f.1).2 f.2))⟩
      map_id := fun X => Subtype.ext (sectionsFunctor.map_id X.obj)
      map_comp := fun f g => Subtype.ext (sectionsFunctor.map_comp f.1 g.1) }
  let G : (equivalences (SSet.LFib (nerve I : SSet.{u}))).Obj ⥤ WideSubcategory W :=
    { obj := fun X => ⟨(kanPoints K hK).obj X⟩
      map := fun f => ⟨(kanPoints K hK).map f.1, objectwiseHomotopyEquivalences_kanPoints_map
        (hK := hK) hη ((SSet.LFib.isInvertibleEdge_nerveEdge_iff _).1
          ((mem_equivalences_hom_iff _).1 f.2))⟩
      map_id := fun X => WideSubcategory.hom_ext _ ((kanPoints K hK).map_id _)
      map_comp := fun f g => WideSubcategory.hom_ext _ ((kanPoints K hK).map_comp f.1 g.1) }
  let M : WideSubcategory W ⥤ WideSubcategory W :=
    { obj := fun X => ⟨(kanDiagrams ⋙ kanValues K hK).obj X.obj⟩
      map := fun f => ⟨(kanDiagrams ⋙ kanValues K hK).map f.1,
        (objectwiseHomotopyEquivalences_iff _).2 fun a => isWeakEquivalence_replacement_map hη
          ((objectwiseHomotopyEquivalences_iff _).1 f.2 a)⟩
      map_id := fun X => WideSubcategory.hom_ext _ ((kanDiagrams ⋙ kanValues K hK).map_id _)
      map_comp := fun f g => WideSubcategory.hom_ext _
        ((kanDiagrams ⋙ kanValues K hK).map_comp f.1 g.1) }
  let σ : 𝟭 _ ⟶ M :=
    { app := fun X => ⟨(diagramUnit K hK η).app X.obj,
        objectwiseHomotopyEquivalences_diagramUnit hη X.obj⟩
      naturality := fun X Y f => WideSubcategory.hom_ext _ ((diagramUnit K hK η).naturality f.1) }
  let τ : F ⋙ G ⟶ M :=
    { app := fun X => ⟨(diagramCounit K hK).app X.obj,
        objectwiseHomotopyEquivalences_diagramCounit (hK := hK) hη X.obj⟩
      naturality := fun X Y f => WideSubcategory.hom_ext _ ((diagramCounit K hK).naturality f.1) }
  let ρ : 𝟭 _ ⟶ G ⋙ F :=
    { app := fun X => ⟨(fibrationUnit K hK η).app X, (mem_equivalences_hom_iff _).2
        ((SSet.LFib.isInvertibleEdge_nerveEdge_iff _).2
          (fibrewiseWeakEquivalences_fibrationUnit (hK := hK) hη X))⟩
      naturality := fun X Y f => Subtype.ext ((fibrationUnit K hK η).naturality f.1) }
  refine ⟨F, ?_, FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag
    F G ((Zigzag.of_hom τ).trans (.of_inv σ)) (.of_inv ρ)⟩
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => (underlying_inclusion_map
    (F.map f)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat.DiagramRectification

end
