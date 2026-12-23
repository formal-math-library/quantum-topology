import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.FurtherNotions.InfinityCat.MarkedMappingEquivalence
import Canon.Lemmas.FurtherNotions.InfinityCat.TransformationClasses
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# The space of natural transformations is that of maps of elements

Let `D` and `F` be diagrams of infinity-categories on a quasicategory `S`.  The space of natural
transformations from `D` to `F` is the complex of maps over `S` from the elements of `D` to those of
`F` that preserve coCartesian edges.  For straightening is fully faithful, and the mapping complexes
of coCartesian fibrations are the mapping spaces of their infinity-category.

## Main results

* `FurtherNotions.exists_transformationSpace`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open InfinityFoundations InfinityCat InfinityCat.CatTransfer InfinityCat.Straightening

namespace FurtherNotions

/-- The coCartesian edges of a map. -/
abbrev coCartesianEdges {X S : SSet.{u}} (p : X ⟶ S) : Set (X _⦋1⦌) :=
  {e | IsCoCartesianEdge p e}

/-- **The space of natural transformations is that of maps of elements** that preserve coCartesian
edges. -/
theorem exists_transformationSpace {S : SSet.{u}} [Quasicategory S]
    (D F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}) :
    ∃ f : SSet.uliftFunctor.{u + 1, u}.obj (mapMarked (catElements.proj D)
          (coCartesianEdges (catElements.proj D)) (catElements.proj F) : SSet.{u}) ⟶
        SSet.mapSpace (sHom (SSet.uliftFunctor.{u + 1, u}.obj S) CatInfty.{u})
          (MapEdge.mapVertex D) (MapEdge.mapVertex F),
      HigherCat.IsWeakEquivalence f := by
  obtain ⟨e, he, -, hobj⟩ := exists_straightening_elements.{u}
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  have := quasicategory_coCartesianFibrationCategory S
  have : Quasicategory (SimplicialNerve (coCartesianSubcategory S).Obj) := this
  have : ∀ X Y : (coCartesianSubcategory S).Obj, KanComplex (sHom X Y) :=
    fun X Y => kanComplex_coCartesianMappingSpace X.1 Y.2
  -- straightening is fully faithful
  obtain ⟨g, hg, hg'⟩ :=
    isFullyFaithful_iff.1 (he S).isFullyFaithful_mapSpace (MapEdge.mapVertex D)
      (MapEdge.mapVertex F)
  have h : ∃ g : SSet.mapSpace (coCartesianFibrationCategory S)
      ((e S).app _ (MapEdge.mapVertex D)) ((e S).app _ (MapEdge.mapVertex F)) ⟶
        SSet.mapSpace (sHom (SSet.uliftFunctor.{u + 1, u}.obj S) CatInfty.{u})
          (MapEdge.mapVertex D) (MapEdge.mapVertex F), HigherCat.IsWeakEquivalence g :=
    ⟨g, HigherCat.isWeakEquivalence_of_homotopyInverse g _ (Quot.sound hg') (Quot.sound hg)⟩
  -- its values are equivalent to the elements
  obtain ⟨X, a, a', hX, ha, ha', haa, haa'⟩ := exists_object_elements (E := e S) D (hobj S D)
  obtain ⟨Y, b, b', hY, hb, hb', hbb, hbb'⟩ := exists_object_elements (E := e S) F (hobj S F)
  have hD := isCoCartesianFibration_catElementsProj D
  have hF := isCoCartesianFibration_catElementsProj F
  have h₁ := isWeakEquivalence_mapMarkedConj hF Y.2 (M := coCartesianEdges (catElements.proj D))
    (M' := coCartesianEdges X.1.hom) (Over.w a') (fun e he => ha' e he) (Over.w b) hb (Over.w a)
    (fun e he => ha e he) (Over.w b') hb' (areNaturallyEquivalentOver_symm hD haa) haa'
    (areNaturallyEquivalentOver_symm hF hbb) hbb'
  have h₂ := SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map.{u + 1}
    (h₁.comp (HigherCat.isWeakEquivalence_of_isIso (mappingSpaceIso X.1 Y.2).inv))
  rw [hX, hY] at h
  obtain ⟨g, hg⟩ := h
  exact ⟨_, h₂.comp (HigherCat.IsWeakEquivalence.comp
    (FurtherTheory.AnimatedEquivalence.isWeakEquivalence_mappingUnit
      (C := (coCartesianSubcategory S).Obj) X Y) hg)⟩

end FurtherNotions
