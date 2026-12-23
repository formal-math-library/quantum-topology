import Canon.DerivedGeometry.PrestackProduct
import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.FunctorDeRham
import Canon.Lemmas.LanglandsSpectral.SL.DiagonalEnlargements
import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Pairs and enlargements of finite subsets

The non-empty finite subsets of the values of a functor have pairs, enlargements `T ⊆ U` and
enlargements of pairs, with diagonal, union and trivial enlargements.  A functor carries these to
data of the same kind, and so for every prestack `S` they give such data on `S × Ran X` over `S`.

## Main definitions

* `LanglandsSpectral.finiteSubsetsEnlargements P`: the data over the terminal functor.
* `LanglandsSpectral.DiagonalEnlargements.map`: their images.
* `LanglandsSpectral.timesDeRham S`: the functor `F ↦ S × F_dR`.
* `LanglandsSpectral.ranEnlargements S X`: the data on `S × Ran X` over `S`.
-/

universe w v u

open CategoryTheory DerivedGeometry

noncomputable section

namespace LanglandsSpectral

section

variable {C : Type w} [Category.{v} C] (P : C ⥤ Type u)

/-- The pairs of finite subsets. -/
abbrev subsetPairs : C ⥤ Type u :=
  FunctorToTypes.prod (finiteSubsets P) (finiteSubsets P)

/-- The enlargements of a finite subset, as pairs. -/
def subsetEnlargements : Subfunctor (subsetPairs P) where
  obj _ := {p | p.1.1 ⊆ p.2.1}
  map _ _ hp := Set.image_mono hp

/-- The union of the members of a pair. -/
def subsetUnion : subsetPairs P ⟶ finiteSubsets P where
  app S := ↾fun p => ⟨p.1.1 ∪ p.2.1, p.1.2.1.union p.2.2.1, p.1.2.2.mono Set.subset_union_left⟩
  naturality S S' f := by
    ext p
    exact Subtype.ext (Set.image_union _ _ _).symm

/-- The enlargement of the first member of a pair to the union. -/
def subsetToUnion : subsetPairs P ⟶ (subsetEnlargements P).toFunctor where
  app S := ↾fun p => ⟨(p.1, (subsetUnion P).app S p), Set.subset_union_left⟩
  naturality S S' f := by
    ext p
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Set.image_union _ _ _).symm))

/-- The enlargement of the second member of a pair to the union. -/
def subsetToUnion' : subsetPairs P ⟶ (subsetEnlargements P).toFunctor where
  app S := ↾fun p => ⟨(p.2, (subsetUnion P).app S p), Set.subset_union_right⟩
  naturality S S' f := by
    ext p
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (Set.image_union _ _ _).symm))

/-- The smaller end of an enlargement. -/
abbrev subsetSrc : (subsetEnlargements P).toFunctor ⟶ finiteSubsets P :=
  (subsetEnlargements P).ι ≫ FunctorToTypes.prod.fst

/-- The larger end of an enlargement. -/
abbrev subsetTgt : (subsetEnlargements P).toFunctor ⟶ finiteSubsets P :=
  (subsetEnlargements P).ι ≫ FunctorToTypes.prod.snd

/-- The trivial enlargement. -/
def subsetTrivial : finiteSubsets P ⟶ (subsetEnlargements P).toFunctor where
  app S := ↾fun T => ⟨(T, T), Set.Subset.refl _⟩

/-- Finite subsets with their pairs and enlargements, over the terminal functor. -/
def finiteSubsetsEnlargements :
    DiagonalEnlargements (T := C ⥤ Type u)
      ({ app := fun _ => ↾fun _ => PUnit.unit } :
        finiteSubsets P ⟶ (Functor.const C).obj PUnit.{u + 1}) where
  pairs := subsetPairs P
  enlarged := (subsetEnlargements P).toFunctor
  enlargedPairs := FunctorToTypes.prod (subsetEnlargements P).toFunctor
    (subsetEnlargements P).toFunctor
  fst := FunctorToTypes.prod.fst
  snd := FunctorToTypes.prod.snd
  diag := FunctorToTypes.prod.lift (𝟙 _) (𝟙 _)
  union := subsetUnion P
  src := subsetSrc P
  tgt := subsetTgt P
  trivial := subsetTrivial P
  srcPair := FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ subsetSrc P)
    (FunctorToTypes.prod.snd ≫ subsetSrc P)
  tgtPair := FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ subsetTgt P)
    (FunctorToTypes.prod.snd ≫ subsetTgt P)
  trivialPair := FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ subsetTrivial P)
    (FunctorToTypes.prod.snd ≫ subsetTrivial P)
  toUnion := FunctorToTypes.prod.lift (subsetToUnion P) (subsetToUnion' P)
  enlargedFst := FunctorToTypes.prod.fst
  enlargedSnd := FunctorToTypes.prod.snd
  fst_comp := rfl
  diag_fst := rfl
  diag_snd := rfl
  diag_union := by
    ext S T
    exact Subtype.ext (Set.union_self _)
  src_comp := rfl
  trivial_src := rfl
  trivial_tgt := rfl
  trivialPair_srcPair := rfl
  trivialPair_tgtPair := rfl
  toUnion_srcPair := rfl
  toUnion_tgtPair := rfl
  diag_toUnion := by
    ext S T <;>
    · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
      exact Set.union_self T.1
  srcPair_fst := rfl
  srcPair_snd := rfl
  tgtPair_fst := rfl
  tgtPair_snd := rfl
  trivialPair_enlargedFst := rfl
  trivialPair_enlargedSnd := rfl

end

section

variable {T T' : Type*} [Category* T] [Category* T'] {P S : T} {p : P ⟶ S}

/-- The image of pairs and enlargements under a functor, over a new base. -/
def DiagonalEnlargements.map (E : DiagonalEnlargements p) (L : T ⥤ T') {S' : T'}
    (q : L.obj P ⟶ S') (h₁ : L.map E.snd ≫ q = L.map E.fst ≫ q)
    (h₂ : L.map E.src ≫ q = L.map E.tgt ≫ q) : DiagonalEnlargements q where
  pairs := L.obj E.pairs
  enlarged := L.obj E.enlarged
  enlargedPairs := L.obj E.enlargedPairs
  fst := L.map E.fst
  snd := L.map E.snd
  diag := L.map E.diag
  union := L.map E.union
  src := L.map E.src
  tgt := L.map E.tgt
  trivial := L.map E.trivial
  srcPair := L.map E.srcPair
  tgtPair := L.map E.tgtPair
  trivialPair := L.map E.trivialPair
  toUnion := L.map E.toUnion
  enlargedFst := L.map E.enlargedFst
  enlargedSnd := L.map E.enlargedSnd
  fst_comp := h₁
  diag_fst := by rw [← L.map_comp, E.diag_fst, L.map_id]
  diag_snd := by rw [← L.map_comp, E.diag_snd, L.map_id]
  diag_union := by rw [← L.map_comp, E.diag_union, L.map_id]
  src_comp := h₂
  trivial_src := by rw [← L.map_comp, E.trivial_src, L.map_id]
  trivial_tgt := by rw [← L.map_comp, E.trivial_tgt, L.map_id]
  trivialPair_srcPair := by rw [← L.map_comp, E.trivialPair_srcPair, L.map_id]
  trivialPair_tgtPair := by rw [← L.map_comp, E.trivialPair_tgtPair, L.map_id]
  toUnion_srcPair := by rw [← L.map_comp, E.toUnion_srcPair, L.map_id]
  toUnion_tgtPair := by rw [← L.map_comp, E.toUnion_tgtPair, L.map_comp]
  diag_toUnion := by rw [← L.map_comp, E.diag_toUnion, L.map_comp]
  srcPair_fst := by rw [← L.map_comp, E.srcPair_fst, L.map_comp]
  srcPair_snd := by rw [← L.map_comp, E.srcPair_snd, L.map_comp]
  tgtPair_fst := by rw [← L.map_comp, E.tgtPair_fst, L.map_comp]
  tgtPair_snd := by rw [← L.map_comp, E.tgtPair_snd, L.map_comp]
  trivialPair_enlargedFst := by rw [← L.map_comp, E.trivialPair_enlargedFst, L.map_comp]
  trivialPair_enlargedSnd := by rw [← L.map_comp, E.trivialPair_enlargedSnd, L.map_comp]

end

variable {k : Type u} [CommRing k] (S : Prestack k)

/-- The de Rham prestack of a functor of points times a prestack, functorially. -/
@[simps]
def timesDeRham : (CommAlgCat.{u} k ⥤ Type u) ⥤ Prestack k where
  obj F := Prestack.prod S ((functorDeRham k).obj F)
  map α := Prestack.prod.map (𝟙 S) ((functorDeRham k).map α)
  map_id F := by
    rw [CategoryTheory.Functor.map_id]
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
      ((Limits.pullback.lift_fst _ _ _).trans (by simp; rfl))
      ((Limits.pullback.lift_snd _ _ _).trans (by simp; rfl))))
  map_comp α β := by
    rw [CategoryTheory.Functor.map_comp]
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
      ((Limits.pullback.lift_fst _ _ _).trans ?_) ((Limits.pullback.lift_snd _ _ _).trans ?_)))
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (Limits.pullback.lift_fst _ _ _))))).symm.trans rfl
    · exact ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Limits.pullback.lift_snd _ _ _)).trans
          (Category.assoc _ _ _))))).symm.trans rfl

/-- A map of functors of points lies over the base. -/
theorem timesDeRham_map_fst {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G) :
    (timesDeRham S).map α ≫ Prestack.prod.fst S ((functorDeRham k).obj G) =
      Prestack.prod.fst S ((functorDeRham k).obj F) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)))

/-- The finite subsets of the points of `X` times `S`, with pairs and enlargements, over `S`. -/
def ranEnlargements (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    DiagonalEnlargements (Prestack.prod.fst S (Prestack.ranSpace X)) :=
  (finiteSubsetsEnlargements (Prestack.algebraPoints X)).map (timesDeRham S)
    (Prestack.prod.fst S ((functorDeRham k).obj (finiteSubsets (Prestack.algebraPoints X))))
    ((timesDeRham_map_fst S _).trans (timesDeRham_map_fst S _).symm)
    ((timesDeRham_map_fst S _).trans (timesDeRham_map_fst S _).symm)

end LanglandsSpectral

end
