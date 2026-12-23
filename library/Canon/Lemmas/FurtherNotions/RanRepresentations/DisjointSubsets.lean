import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.FurtherNotions.RanRepresentations.ClusterSets
import Canon.Lemmas.FurtherNotions.RanRepresentations.SpreadOver
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedRan

/-!
# Families of pairwise disjoint finite subsets of a curve

The families of non-empty finite subsets of points of a curve whose graphs are pairwise disjoint
form a prestack over the Ran space, by taking unions.  The tuples of points with labels in clusters,
where points of different clusters have disjoint graphs, have such a family of entries.  Surjections
of labels over the clusters give diagonals between these open loci of the powers of the curve, and
restrictions of the prestacks `W_Ran` over them.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2 and 4.2.

## Main definitions

* `FurtherNotions.disjointRan X m`: the families of pairwise disjoint finite subsets.
* `FurtherNotions.clusterTuples X I`: the tuples whose clusters are disjoint, with
  `FurtherNotions.clusterTuples.diagonal` and `FurtherNotions.clusterTuples.toDisjoint`.
* `FurtherNotions.toDisjointSpread X W m`: the prestacks `W_Ran` over these tuples, as a diagram over
  the one over the families of subsets.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {m : ℕ}

section Disjoint

variable (m : ℕ)

/-- The families of finite subsets of points with pairwise disjoint graphs. -/
def disjointSubsets : Subfunctor (marks (finiteSubsets (Prestack.algebraPoints X)) (Labels m)) where
  obj R := {S | ∀ c d, c ≠ d → ∀ x ∈ (S c).1, ∀ y ∈ (S d).1, ClassicalLanglands.LiesOffGraphs
    (fun _ : PUnit.{1} => (x : (specOver.obj R).unop ⟶ X).left) (𝟙 _)
      (y : (specOver.obj R).unop ⟶ X).left}
  map f S hS := by
    rintro c d h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hS c d h x hx y hy).restrict (specOver.map f).unop.left

namespace disjointSubsets

/-- The subset of a cluster. -/
def part (c : Fin (m + 1)) :
    (disjointSubsets X m).toFunctor ⟶ finiteSubsets (Prestack.algebraPoints X) :=
  (disjointSubsets X m).ι ≫ { app _ := ↾fun S => S ⟨c⟩ }

/-- The union of the subsets. -/
def union : (disjointSubsets X m).toFunctor ⟶ finiteSubsets (Prestack.algebraPoints X) where
  app R := ↾fun S => ⟨⋃ c, (S.1 c).1, Set.finite_iUnion fun c => (S.1 c).2.1,
    Set.nonempty_iUnion.2 ⟨⟨0⟩, (S.1 ⟨0⟩).2.2⟩⟩
  naturality R R' f := by
    ext S
    exact Subtype.ext (Set.image_iUnion (f := (Prestack.algebraPoints X).map f)).symm

end disjointSubsets

/-- The prestack of families of pairwise disjoint finite subsets of the curve. -/
def disjointRan : Prestack k :=
  (functorDeRham k).obj (disjointSubsets X m).toFunctor

/-- The subset of a cluster. -/
def disjointRan.part (c : Fin (m + 1)) : disjointRan X m ⟶ Prestack.ranSpace X :=
  (functorDeRham k).map (disjointSubsets.part X m c)

/-- The union of the subsets. -/
def disjointRan.union : disjointRan X m ⟶ Prestack.ranSpace X :=
  (functorDeRham k).map (disjointSubsets.union X m)

end Disjoint

variable (I : ClusterSet.{u} m)

/-- The tuples of points with given labels, those of different clusters with disjoint graphs. -/
def disjointMarks : Subfunctor (marks (Prestack.algebraPoints X) (Labels I.last)) where
  obj R := {x | ∀ i j, I.cluster i.down ≠ I.cluster j.down → ClassicalLanglands.LiesOffGraphs
    (fun _ : PUnit.{1} => (x i : (specOver.obj R).unop ⟶ X).left) (𝟙 _)
      (x j : (specOver.obj R).unop ⟶ X).left}
  map f x hx := by
    intro i j h
    exact (hx i j h).restrict (specOver.map f).unop.left

namespace disjointMarks

/-- The sets of entries of the clusters. -/
def entries : (disjointMarks X I).toFunctor ⟶ (disjointSubsets X m).toFunctor where
  app R := ↾fun x => ⟨fun c => ⟨x.1 '' {i | I.cluster i.down = c.down},
    (Set.toFinite _).image _, have ⟨i, hi⟩ := I.surjective c.down
    ⟨_, ⟨i⟩, hi, rfl⟩⟩, by
      rintro c d h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact x.2 i j fun e => h (ULift.ext _ _ (hi.symm.trans (e.trans hj)))⟩
  naturality R R' f := by
    ext x
    exact Subtype.ext (funext fun c => Subtype.ext (Set.image_image
      ((Prestack.algebraPoints X).map f) x.1 {i | I.cluster i.down = c.down}).symm)

variable {I} {J : ClusterSet.{u} m} (f : I ⟶ J)

/-- The diagonal of a surjection of labels over the clusters. -/
def diagonal : (disjointMarks X J).toFunctor ⟶ (disjointMarks X I).toFunctor where
  app R := ↾fun x => ⟨fun i => x.1 ⟨f.1 i.down⟩, fun i j h => x.2 _ _ fun e => h
    ((congrFun f.2.2 i.down).symm.trans (e.trans (congrFun f.2.2 j.down)))⟩

/-- Diagonals do not change the sets of entries. -/
theorem diagonal_entries : diagonal X f ≫ entries X I = entries X J := by
  ext R x
  refine Subtype.ext (funext fun c => Subtype.ext (Set.ext fun y => ⟨?_, ?_⟩))
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨f.1 i.down⟩, (congrFun f.2.2 i.down).trans hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hi⟩ := f.2.1 j.down
    exact ⟨⟨i⟩, (congrFun f.2.2 i).symm.trans ((congrArg J.cluster hi).trans hj),
      congrArg x.1 (ULift.ext _ _ hi)⟩

variable (I) in
/-- The union of the sets of entries of the clusters is the set of all entries. -/
theorem entries_union : entries X I ≫ disjointSubsets.union X m =
    (disjointMarks X I).ι ≫ rangeMarks X _ := by
  ext R x
  refine Subtype.ext (Set.ext fun y => Set.mem_iUnion.trans ⟨?_, ?_⟩)
  · rintro ⟨c, i, -, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨I.cluster i.down⟩, i, rfl, hi⟩

end disjointMarks

/-- The prestack of these tuples, an open locus in a power of the curve. -/
def clusterTuples : Prestack k :=
  (functorDeRham k).obj (disjointMarks X I).toFunctor

namespace clusterTuples

/-- The tuple. -/
def toTuples : clusterTuples X I ⟶ tuplesDeRham X (Labels I.last) :=
  (functorDeRham k).map (disjointMarks X I).ι ≫ (tuplesMarks X (Labels I.last)).inv

/-- The sets of entries of the clusters. -/
def toDisjoint : clusterTuples X I ⟶ disjointRan X m :=
  (functorDeRham k).map (disjointMarks.entries X I)

/-- The union of the sets of entries of the clusters is the set of all entries. -/
theorem toDisjoint_union :
    toDisjoint X I ≫ disjointRan.union X m = toTuples X I ≫ tupleRange X _ := by
  have h : (tuplesMarks X (Labels.{u} I.last)).inv ≫ tupleRange X _ =
      (functorDeRham k).map (rangeMarks X _) := (Iso.inv_comp_eq _).2 rfl
  refine ((functorDeRham k).map_comp _ _).symm.trans
    ((congrArg (functorDeRham k).map (disjointMarks.entries_union X I)).trans ?_)
  exact ((functorDeRham k).map_comp _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
    (Category.assoc _ _ _).symm)

variable {I} {J K : ClusterSet.{u} m}

/-- The diagonal of a surjection of labels over the clusters. -/
def diagonal (f : I ⟶ J) : clusterTuples X J ⟶ clusterTuples X I :=
  (functorDeRham k).map (disjointMarks.diagonal X f)

variable (I) in
/-- The diagonal of the identity is the identity. -/
theorem diagonal_id : diagonal X (𝟙 I) = 𝟙 _ :=
  (functorDeRham k).map_id _

/-- The diagonal of a composite is the composite of the diagonals, in the opposite order. -/
theorem diagonal_comp (f : I ⟶ J) (g : J ⟶ K) :
    diagonal X (f ≫ g) = diagonal X g ≫ diagonal X f :=
  (functorDeRham k).map_comp (disjointMarks.diagonal X g) (disjointMarks.diagonal X f)

/-- Diagonals do not change the family of the sets of entries of the clusters. -/
theorem diagonal_toDisjoint (f : I ⟶ J) : diagonal X f ≫ toDisjoint X I = toDisjoint X J :=
  ((functorDeRham k).map_comp _ _).symm.trans
    (congrArg (functorDeRham k).map (disjointMarks.diagonal_entries X f))

end clusterTuples

/-- The prestack `W_Ran` over the families of pairwise disjoint finite subsets. -/
abbrev disjointSpread (m : ℕ) : Prestack k :=
  spreadOver X W (disjointRan.union X m)

/-- The prestack `W_Ran` over the disjoint locus of a power. -/
abbrev clusterSpread : Prestack k :=
  spreadOver X W (clusterTuples.toDisjoint X I ≫ disjointRan.union X m)

namespace clusterSpread

/-- The map to the prestack over the families of disjoint subsets. -/
abbrev toDisjoint : clusterSpread X W I ⟶ disjointSpread X W m :=
  spreadOver.map W (clusterTuples.toDisjoint X I) rfl

variable {I} {J : ClusterSet.{u} m} (f : I ⟶ J)

/-- The restriction along a diagonal. -/
abbrev diagonal : clusterSpread X W J ⟶ clusterSpread X W I :=
  spreadOver.map W (clusterTuples.diagonal X f) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ disjointRan.union X m) (clusterTuples.diagonal_toDisjoint X f)))

/-- The restriction along a diagonal commutes with the maps to the prestack over the families of
disjoint subsets. -/
theorem diagonal_toDisjoint : diagonal X W f ≫ toDisjoint X W I = toDisjoint X W J :=
  spreadOver.map_comp W (clusterTuples.diagonal_toDisjoint X f) _ _ _

end clusterSpread

variable (m) in
/-- The prestacks over the disjoint loci of the powers, with the restrictions along diagonals. -/
def clusterDiagram : (ULiftHom.{u + 1} (ClusterSet.{u} m))ᵒᵖ ⥤ SSet.{u + 1} where
  obj I := Prestack.dgPoints (clusterSpread X W (ULiftHom.objDown I.unop))
  map f := Prestack.dgPointsMap (clusterSpread.diagonal X W (ULiftHom.down.map f.unop))
  map_id _ := (congrArg Prestack.dgPointsMap (spreadOver.map_id W
    (clusterTuples.diagonal_id X _) _)).trans (Prestack.dgPointsMap_id _)
  map_comp f f' := (congrArg Prestack.dgPointsMap (spreadOver.map_comp W
    (clusterTuples.diagonal_comp X (ULiftHom.down.map f'.unop) (ULiftHom.down.map f.unop)).symm
      _ _ _).symm).trans (Prestack.dgPointsMap_comp _ _)

variable (m) in
/-- **They restrict the prestack over the families of pairwise disjoint finite subsets.** -/
def toDisjointSpread : clusterDiagram X W m ⟶
    (Functor.const (ULiftHom.{u + 1} (ClusterSet.{u} m))ᵒᵖ).obj
      (Prestack.dgPoints (disjointSpread X W m) : SSet.{u + 1}) where
  app I := Prestack.dgPointsMap (clusterSpread.toDisjoint X W (ULiftHom.objDown I.unop))
  naturality _ _ f := (Prestack.dgPointsMap_comp _ _).symm.trans ((congrArg Prestack.dgPointsMap
    (clusterSpread.diagonal_toDisjoint X W (ULiftHom.down.map f.unop))).trans
      (Category.comp_id _).symm)

end FurtherNotions

end
