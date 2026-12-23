import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.UnderSpectral
import Canon.Lemmas.FurtherNotions.RanRepresentations.DisjointSubsets
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# The disjoint subsets of the tuples over diagonals

A tuple over a diagonal of Hecke colours with several clusters has the sets of its entries in the
clusters, which are disjoint.  Labels over the clusters that map to those of its target give a tuple
of points in the disjoint locus of a power of the curve, with the same sets.

## Main definitions

* `FurtherNotions.ClusterSet.readClusters`: the disjoint subsets.
* `FurtherNotions.ClusterSet.readLabels`: the points with given labels, with
  `FurtherNotions.ClusterSet.image_labelUnder`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry LanglandsStatement SatakeTheory
  ClassicalLanglands
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace FurtherNotions.ClusterSet

variable {m : ℕ}

/-- The operations of the diagonals. -/
abbrev Diagonals (m : ℕ) : Type (u + 1) :=
  InfinityCat.Operation (toColour.{u} (m := m) ⋙ FactorisationOperad.toFinPtd)

/-- The labels of the output of a diagonal, beside the module without labels. -/
abbrev labelAt (q : Diagonals.{u} m) :
    Fin (outputSlot ((ColourMarks.besideAlong toColour).obj q)).labels ≃ Fin (q.tgt.last + 1) :=
  (ColourMarks.besideAt q).labelEquiv

/-- Parts of diagonals have the labels of their surjections. -/
theorem labelAt_outputSlotLabel {q q' : Diagonals.{u} m} (f : q ⟶ q') (i) :
    labelAt q (outputSlotLabel ((ColourMarks.besideAlong toColour).map f) i) =
      f.post.1 (labelAt q' i) :=
  ColourOperation.labelEquiv_outputSlotLabel (besideOperation.map
    ((InfinityCat.Operation.along toColour FactorisationOperad.toFinPtd).map f)) i

/-- They have the same clusters. -/
theorem cluster_outputSlotLabel {q q' : Diagonals.{u} m} (f : q ⟶ q') (i) :
    q.tgt.cluster (labelAt q (outputSlotLabel ((ColourMarks.besideAlong toColour).map f) i)) =
      q'.tgt.cluster (labelAt q' i) :=
  (congrArg q.tgt.cluster (labelAt_outputSlotLabel f i)).trans (congrFun f.post.2.2 _)

/-- Parts of diagonals have all labels. -/
theorem surjective_outputSlotLabel {q q' : Diagonals.{u} m} (f : q ⟶ q') :
    Function.Surjective (outputSlotLabel ((ColourMarks.besideAlong toColour).map f)) := fun i => by
  obtain ⟨j, hj⟩ := f.post.2.1 (labelAt q i)
  refine ⟨(labelAt q').symm j, (labelAt q).injective ((labelAt_outputSlotLabel f _).trans ?_)⟩
  exact (congrArg f.post.1 ((labelAt q').apply_symm_apply j)).trans hj

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- Points of tuples with labels of different clusters have disjoint graphs. -/
theorem liesOffGraphs {q : Diagonals.{u} m} {R : CommAlgCat.{u} k}
    (x : HeckeTuple X ((ColourMarks.besideAlong toColour).obj q, R)) {i j}
    (h : q.tgt.cluster (labelAt q i) ≠ q.tgt.cluster (labelAt q j)) :
    LiesOffGraphs (fun _ : PUnit.{1} => (x.1 i).left) (𝟙 _) (x.1 j).left :=
  x.2 i j fun h' => h (((ColourMarks.besideAt q).sameCluster_iff i j).1 h')

/-- The sets of entries of the clusters of a tuple. -/
def readClusters : operationOver k (ColourMarks.besideAlong (toColour.{u} (m := m))) ⋙
    heckeTupleFunctor X ⟶ pointsOver _ (disjointSubsets X m).toFunctor where
  app p := ↾fun x => ⟨⟨fun c => ⟨x.down.1 '' {i | p.1.tgt.cluster (labelAt p.1 i) = c.down},
    (Set.toFinite _).image _, by
      obtain ⟨i, hi⟩ := p.1.tgt.surjective c.down
      exact ⟨_, (labelAt p.1).symm i,
        (congrArg _ ((labelAt p.1).apply_symm_apply i)).trans hi, rfl⟩⟩,
    by
      rintro c d h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact liesOffGraphs X x.down fun h' => h (ULift.ext _ _ (hi.symm.trans (h'.trans hj)))⟩⟩
  naturality p p' f := by
    ext x
    refine congrArg ULift.up (Subtype.ext (funext fun c => Subtype.ext ?_))
    refine (Set.Subset.antisymm ?_ ?_ : _ '' _ = _ '' (_ '' _))
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨_, ⟨outputSlotLabel ((ColourMarks.besideAlong toColour).map f.1) j,
        (cluster_outputSlotLabel f.1 j).trans hj, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨j, rfl⟩ := surjective_outputSlotLabel f.1 i
      exact ⟨j, (cluster_outputSlotLabel f.1 j).symm.trans hi, rfl⟩

variable {I : ClusterSet.{u} m}

/-- The label of the output at a given label. -/
abbrev labelUnder (x : OperationUnder (toColour.{u} (m := m) ⋙ FactorisationOperad.toFinPtd) I)
    (i : Labels.{u} I.last) : Fin (outputSlot ((besideUnder toColour I).obj x)).labels :=
  (labelAt x.operation).symm (x.map.1 i.down)

/-- It has the same cluster. -/
theorem cluster_labelUnder
    (x : OperationUnder (toColour.{u} (m := m) ⋙ FactorisationOperad.toFinPtd) I) (i) :
    x.operation.tgt.cluster (labelAt x.operation (labelUnder x i)) = I.cluster i.down :=
  (congrArg x.operation.tgt.cluster ((labelAt x.operation).apply_symm_apply _)).trans
    (congrFun x.map.2.2 _)

/-- The points at all labels of a cluster are those at the given labels of this cluster. -/
theorem image_labelUnder
    (x : OperationUnder (toColour.{u} (m := m) ⋙ FactorisationOperad.toFinPtd) I) {S : Type*}
    (y : Fin (outputSlot ((besideUnder toColour I).obj x)).labels → S) (c : Fin (m + 1)) :
    y '' {i | x.operation.tgt.cluster (labelAt x.operation i) = c} =
      (fun i => y (labelUnder x i)) '' {i | I.cluster i.down = c} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := x.map.2.1 (labelAt x.operation i)
    have h : labelUnder x ⟨j⟩ = i :=
      (congrArg (labelAt x.operation).symm hj).trans ((labelAt x.operation).symm_apply_apply i)
    exact ⟨⟨j⟩, (cluster_labelUnder x ⟨j⟩).symm.trans ((congrArg
      (fun i => x.operation.tgt.cluster (labelAt x.operation i)) h).trans hi), congrArg y h⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, (cluster_labelUnder x i).trans hi, rfl⟩

/-- Parts keep it. -/
theorem outputSlotLabel_labelUnder
    {x x' : OperationUnder (toColour.{u} (m := m) ⋙ FactorisationOperad.toFinPtd) I} (f : x ⟶ x')
    (i) : outputSlotLabel ((besideUnder toColour I).map f) (labelUnder x' i) = labelUnder x i := by
  refine (labelAt x.operation).injective ((labelAt_outputSlotLabel f.1 _).trans ?_)
  refine (congrArg f.1.post.1 ((labelAt x'.operation).apply_symm_apply _)).trans ?_
  exact (congrArg (fun h : I ⟶ x.operation.tgt => h.1 i.down) f.2).trans
    ((labelAt x.operation).apply_symm_apply _).symm

variable (I) in
/-- The points of a tuple with given labels. -/
def readLabels : operationOver k (besideUnder toColour I) ⋙ heckeTupleFunctor X ⟶
    pointsOver _ (disjointMarks X I).toFunctor where
  app p := ↾fun x => ⟨⟨fun i => x.down.1 (labelUnder p.1 i), fun i j h =>
    liesOffGraphs X x.down fun h' => h ((cluster_labelUnder p.1 i).symm.trans
      (h'.trans (cluster_labelUnder p.1 j)))⟩⟩
  naturality p p' f := by
    ext x
    refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
    exact congrArg (fun l => (algSpec (CommRingCat.of k)).map f.2.op ≫ x.down.1 l)
      (outputSlotLabel_labelUnder f.1 i)

end FurtherNotions.ClusterSet

end
