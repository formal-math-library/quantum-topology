import Canon.Lemmas.Checks.FunctorSpace.AllDirections
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FirstVertex
import Canon.Lemmas.InfinityTwo.CoreRows
import Canon.Lemmas.InfinityTwo.MapsToQuasicategory
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TripleAssembly

/-!
# Completeness of the maps from simplices to the levels

Let `P` be a Reedy fibrant object with the Segal condition whose level `0` is a space. If the cores
of its levels form a complete Segal space, then so do the cores of the maps from each simplex to its
levels.

## Main results

* `AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram`
* `AdditionalLemmas.InfinityTwo.IsReedyFibrant.isCompleteSegalSpace_coreRow`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory HigherFusion HigherCat
open Checks.FunctorSpace
open InfinityCat (core coreMap IsEquivalence classifyingDiagram classifyingDiagramMap)

namespace AdditionalLemmas.InfinityTwo

/-- Maps of simplices are weak equivalences. -/
theorem isWeakEquivalence_stdSimplex_map {b c : SimplexCategory} (f : b ⟶ c) :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.{u}.map f) := by
  have h : ∀ n : ℕ, HigherCat.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) := fun n =>
    (IsWeakEquivalence.of_anodyneExtensions
      (FurtherTheory.AnimatedEquivalence.anodyneExtensions_firstVertex n)).of_comp_left (by
        rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _)]
        exact isWeakEquivalence_id _)
  refine (h c.len).of_comp_right ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (SSet.stdSimplex.isTerminalObj₀.from Δ[b.len])]
  exact h b.len

/-- The map of cores of a weak equivalence of spaces is a weak equivalence. -/
theorem isWeakEquivalence_coreMap_of_kanComplex {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {f : X ⟶ Y} (hf : HigherCat.IsWeakEquivalence f) : HigherCat.IsWeakEquivalence (coreMap f) := by
  have := InfinityCat.kanComplex_core_of_innerHorns X
  have := InfinityCat.kanComplex_core_of_innerHorns Y
  rw [← SSet.isEquivalence_iff_isWeakEquivalence] at hf ⊢
  exact FieldTheoryResults.DefectTriple.isEquivalence_coreMap hf

/-- The classifying diagram of a quasicategory is a complete Segal space. -/
theorem isCompleteSegalSpace_classifyingDiagram (C : SSet.{u}) [SSet.Quasicategory C] :
    IsCompleteSegalSpace (classifyingDiagram C) :=
  (isBifibrant_mapsTo (C := C)).isCompleteSegalSpace

/-- The classifying diagrams of the levels. -/
def simplexRows (P : SimplicialObject SSet.{u}) : SimplicialObject (SimplicialObject SSet.{u}) where
  obj a := classifyingDiagram (P.obj a)
  map f := classifyingDiagramMap (P.map f)
  map_id a := NatTrans.ext (funext fun _ => (congrArg coreMap ((congrArg (ihom _).map
    (P.map_id a)).trans (CategoryTheory.Functor.map_id _ _))).trans (InfinityCat.coreMap_id _))
  map_comp f g := NatTrans.ext (funext fun _ => (congrArg coreMap ((congrArg (ihom _).map
    (P.map_comp f g)).trans (CategoryTheory.Functor.map_comp _ _ _))).trans
      (InfinityCat.coreMap_comp _ _))

variable {P : SimplicialObject SSet.{u}}

/-- **Completeness of the cores of the levels gives completeness of the cores of the maps from the
simplices to the levels**, when the level `0` is a space. -/
theorem IsReedyFibrant.isCompleteSegalSpace_coreRow (hP : IsReedyFibrant P)
    (h₀ : (P _⦋0⦌).KanComplex)
    (hs : ∀ {n : ℕ} (p : Fin (n + 1)),
      (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (splitShape p ∅).ι P))
    (hc : IsCompleteSegalSpace (coreObject P)) (b : ℕ) :
    IsCompleteSegalSpace (coreRow P Δ[b]) := by
  have hq := hP.quasicategory
  refine isCompleteSegalSpace_row (W := simplexRows P) (fun b => ?_)
    (fun a => isCompleteSegalSpace_classifyingDiagram _) ?_ (fun f => ?_) b
  · refine isSegalSpace_of_rlp (X := coreRow P Δ[b]) (hP.power Δ[b]).hasFibrantRestrictions
      (fun d => have := (hP.power Δ[b]).quasicategory d
        InfinityCat.kanComplex_core_of_innerHorns _) fun p => ?_
    exact (hP.power Δ[b]).rlp_res_coreObject _ ((MorphismProperty.arrow_mk_iso_iff _
      (resPowerIso _ P Δ[b])).2 (SSet.trivialFibrations_ihom_map (hs p) Δ[b]))
  · have := fun a => FieldTheoryResults.DefectTriple.isIso_toEHomStdSimplexZero (P.obj a)
    refine hc.of_iso (NatIso.ofComponents (fun a =>
      coreIsoOfIso (asIso (P.obj a).toEHomStdSimplexZero)) fun f => ?_)
    exact (InfinityCat.coreMap_comp _ _).symm.trans ((congrArg coreMap
      (SSet.toEHomStdSimplexZero_comp_eHomWhiskerLeft (P.map f)).symm).trans
        (InfinityCat.coreMap_comp _ _))
  · exact isWeakEquivalence_coreMap_of_kanComplex
      ((isWeakEquivalence_stdSimplex_map f).pre_app (P _⦋0⦌))

end AdditionalLemmas.InfinityTwo
