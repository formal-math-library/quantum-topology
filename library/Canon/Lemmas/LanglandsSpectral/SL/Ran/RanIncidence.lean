import Canon.DerivedGeometry.Ran
import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.LanglandsSpectral.SL.Ran.ElementsDeRham

/-!
# The incidence over the Ran space

Over a non-empty finite subset of the points of a curve over a reduced algebra the incidence is
the points in the union of their graphs.  A tuple has the graphs of its set of entries, so the
incidence over `(X^ι)_dR` is that over the Ran space pulled back along the map taking entries.

## Main definitions and results

* `LanglandsSpectral.ranIncidence X`: the incidence, over the Ran space.
* `LanglandsSpectral.tupleRange X ι`: the map `(X^ι)_dR ⟶ Ran X`, with
  `LanglandsSpectral.tuplesDiagonal_tupleRange`.
* `LanglandsSpectral.isPullback_incidenceRange`: the incidence over tuples is pulled back.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u)

/-- The finite subsets of points with a marked point in the union of their graphs. -/
def markedInGraphs : Subfunctor (FunctorToTypes.prod (finiteSubsets (Prestack.algebraPoints X))
    (marks (Prestack.algebraPoints X) PUnit.{u + 1})) where
  obj S := {p | ClassicalLanglands.LiesInGraphs
    (fun x : p.1.1 => (x.1 : (specOver.obj S).unop ⟶ X).left) (𝟙 (specOver.obj S).unop.left)
    (p.2 PUnit.unit : (specOver.obj S).unop ⟶ X).left}
  map {S S'} f p hp t := by
    obtain ⟨x, hx⟩ := hp.restrict (specOver.map f).unop.left t
    exact ⟨⟨_, Set.mem_image_of_mem _ x.2⟩, hx⟩

/-- The tuples with a marked point in the union of their graphs. -/
def markedTuples : Subfunctor (FunctorToTypes.prod (marks (Prestack.algebraPoints X) ι)
    (marks (Prestack.algebraPoints X) PUnit.{u + 1})) where
  obj S := {p | ClassicalLanglands.LiesInGraphs
    (fun i => (p.1 i : (specOver.obj S).unop ⟶ X).left) (𝟙 (specOver.obj S).unop.left)
    (p.2 PUnit.unit : (specOver.obj S).unop ⟶ X).left}
  map {S S'} f p hp t := by
    obtain ⟨i, hi⟩ := hp.restrict (specOver.map f).unop.left t
    exact ⟨i, hi⟩

/-- The tuples in the larger universe are the marks. -/
def tupleMarks : tupleFunctor X ι ≅
    marks (Prestack.algebraPoints X) ι ⋙ uliftFunctor.{u + 1} :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- The incidence in the larger universe is the marked tuples. -/
def incidenceMarks :
    incidenceFunctor X ι ≅ (markedTuples X ι).toFunctor ⋙ uliftFunctor.{u + 1} :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun p := ULift.up ⟨(p.down.1.1, fun _ => p.down.1.2), p.down.2⟩
      invFun p := ULift.up ⟨(p.down.1.1, p.down.1.2 PUnit.unit), p.down.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ => rfl

variable [Finite ι] [Nonempty ι]

/-- The set of entries of a tuple. -/
def rangeMarks :
    marks (Prestack.algebraPoints X) ι ⟶ finiteSubsets (Prestack.algebraPoints X) where
  app S := ↾fun x => ⟨Set.range x, Set.finite_range x, Set.range_nonempty x⟩
  naturality S S' f := by
    ext x
    exact Subtype.ext (Set.range_comp ((Prestack.algebraPoints X).map f) x)

/-- The set of entries of a tuple with a point in its graphs, with this point. -/
def rangeMarked : (markedTuples X ι).toFunctor ⟶ (markedInGraphs X).toFunctor where
  app S := ↾fun p => ⟨((rangeMarks X ι).app S p.1.1, p.1.2), fun t => by
    obtain ⟨i, hi⟩ := p.2 t
    exact ⟨⟨_, Set.mem_range_self i⟩, hi⟩⟩
  naturality S S' f := by
    ext p
    exact Subtype.ext (Prod.ext (Subtype.ext
      (Set.range_comp ((Prestack.algebraPoints X).map f) _)) rfl)

/-- A marked tuple is a tuple and its entries with a mark in their graphs. -/
theorem isPullback_rangeMarked :
    IsPullback (rangeMarked X ι) ((markedTuples X ι).ι ≫ FunctorToTypes.prod.fst)
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst) (rangeMarks X ι) := by
  refine IsPullback.of_forall_isPullback_app fun S => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun p q ⟨h₁, h₂⟩ => ?_, fun p x h => ?_⟩
  · exact Subtype.ext (Prod.ext h₂ (congrArg (fun r => r.1.2) h₁))
  · refine ⟨⟨(x, p.1.2), fun t => ?_⟩, Subtype.ext (Prod.ext h.symm rfl), rfl⟩
    obtain ⟨⟨a, ha⟩, hy⟩ := p.2 t
    have ha' : a ∈ Set.range x := (congrArg Subtype.val h).le ha
    obtain ⟨i, rfl⟩ := ha'
    exact ⟨i, hy⟩

/-- The incidence over the Ran space. -/
def ranIncidence : Over (Prestack.ranSpace X).points :=
  Over.mk (Prestack.Hom.points ((functorDeRham k).map
    ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)))

/-- The map taking a tuple to its set of entries. -/
def tupleRange : tuplesDeRham X ι ⟶ Prestack.ranSpace X :=
  ObjectProperty.homMk (elementsToDeRham (tupleMarks X ι).hom ≫
    ((functorDeRham k).map (rangeMarks X ι)).hom)

/-- A point in the graphs of a tuple as a point in the graphs of its set of entries. -/
def incidenceRange : (incidenceDeRham X ι).left ⟶ (ranIncidence X).left :=
  (elementsToDeRham (incidenceMarks X ι).hom).left ≫
    Prestack.Hom.points ((functorDeRham k).map (rangeMarked X ι))

/-- **The incidence over tuples is pulled back from the Ran space.** -/
theorem isPullback_incidenceRange :
    IsPullback (incidenceRange X ι) (incidenceDeRham X ι).hom (ranIncidence X).hom
      (Prestack.Hom.points (tupleRange X ι)) := by
  have := isIso_elementsToDeRham (tupleMarks X ι).hom
  have := isIso_elementsToDeRham (incidenceMarks X ι).hom
  have h := elementsToDeRham_naturality (incidenceMarks X ι).hom (tupleMarks X ι).hom
    (incidenceTuple X ι) ((markedTuples X ι).ι ≫ FunctorToTypes.prod.fst) rfl
  exact (IsPullback.of_horiz_isIso ⟨(congrArg CommaMorphism.left h).symm⟩).paste_horiz
    (Prestack.isPullback_functorDeRham (isPullback_rangeMarked X ι))

variable {ι} {κ : Type u} [Finite κ] [Nonempty κ]

/-- **Diagonals of surjections do not change the set of entries.** -/
theorem tuplesDiagonal_tupleRange {φ : ι → κ} (hφ : Function.Surjective φ) :
    tuplesDiagonal X φ ≫ tupleRange X ι = tupleRange X κ := by
  let δ : marks (Prestack.algebraPoints X) κ ⟶ marks (Prestack.algebraPoints X) ι :=
    { app _ := ↾fun x => x ∘ φ }
  have h := elementsToDeRham_naturality (tupleMarks X κ).hom (tupleMarks X ι).hom
    (tupleDiagonal X φ) δ rfl
  have e : δ ≫ rangeMarks X ι = rangeMarks X κ := by
    ext S x
    exact Subtype.ext (hφ.range_comp x)
  refine ObjectProperty.hom_ext _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact congrArg InducedCategory.Hom.hom
    (((functorDeRham k).map_comp δ _).symm.trans (congrArg (functorDeRham k).map e))

/-- A point in the graphs of `x ∘ φ` is, for the sets of entries, the same point. -/
theorem incidenceRestrict_incidenceRange {φ : ι → κ} (hφ : Function.Surjective φ) :
    (incidenceRestrict X φ).left ≫ incidenceRange X κ =
      pullback.fst (incidenceDeRham X ι).hom _ ≫ incidenceRange X ι := by
  let r := animatedAlgebras.reducedPiZero k
  have := isIso_elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X φ)
  have he : incidenceOfPair X φ ≫ (incidenceMarks X κ).hom ≫
      Functor.whiskerRight (rangeMarked X κ) uliftFunctor.{u + 1} =
      elementPairs.fst (incidenceTuple X ι) (tupleDiagonal X φ) ≫ (incidenceMarks X ι).hom ≫
        Functor.whiskerRight (rangeMarked X ι) uliftFunctor.{u + 1} := by
    ext S p
    refine ULift.ext _ _ (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl))
    change Set.range p.1.2.down = Set.range p.1.1.down.1.1
    rw [show p.1.1.down.1.1 = p.1.2.down ∘ φ from congrArg ULift.down p.2]
    exact (hφ.range_comp _).symm
  have hδ : ∀ (μ : Type u) [Finite μ] [Nonempty μ],
      elementsToDeRham ((incidenceMarks X μ).hom ≫
          Functor.whiskerRight (rangeMarked X μ) uliftFunctor.{u + 1}) =
        elementsToDeRham (incidenceMarks X μ).hom ≫
          ((functorDeRham k).map (rangeMarked X μ)).hom := fun μ => by
    refine Eq.trans ?_ (elementsToDeRham_naturality (incidenceMarks X μ).hom _ (𝟙 _)
      (rangeMarked X μ) (Category.id_comp _))
    rw [elementsOverMap_id, Category.id_comp]
  have key : elementsOverMap r (incidenceOfPair X φ) ≫ elementsToDeRham
        ((incidenceMarks X κ).hom ≫ Functor.whiskerRight (rangeMarked X κ) uliftFunctor.{u + 1}) =
      elementsOverMap r (elementPairs.fst (incidenceTuple X ι) (tupleDiagonal X φ)) ≫
        elementsToDeRham ((incidenceMarks X ι).hom ≫
          Functor.whiskerRight (rangeMarked X ι) uliftFunctor.{u + 1}) := by
    have h₁ := elementsToDeRham_naturality
      (incidenceOfPair X φ ≫ (incidenceMarks X κ).hom ≫
        Functor.whiskerRight (rangeMarked X κ) uliftFunctor.{u + 1})
      ((incidenceMarks X κ).hom ≫ Functor.whiskerRight (rangeMarked X κ) uliftFunctor.{u + 1})
      (incidenceOfPair X φ) (𝟙 _) (Category.comp_id _).symm
    have h₂ := elementsToDeRham_naturality
      (elementPairs.fst (incidenceTuple X ι) (tupleDiagonal X φ) ≫ (incidenceMarks X ι).hom ≫
        Functor.whiskerRight (rangeMarked X ι) uliftFunctor.{u + 1})
      ((incidenceMarks X ι).hom ≫ Functor.whiskerRight (rangeMarked X ι) uliftFunctor.{u + 1})
      (elementPairs.fst (incidenceTuple X ι) (tupleDiagonal X φ))
      (𝟙 _) (Category.comp_id _).symm
    rw [h₁, h₂, he]
  refine (cancel_epi (elementPairsComparison r (incidenceTuple X ι) (tupleDiagonal X φ))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (comparison_incidenceRestrict X φ)).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (elementPairsComparison_fst _ _ _))).symm))
  rw [hδ, hδ] at key
  exact congrArg CommaMorphism.left key

end LanglandsSpectral

end
