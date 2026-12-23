import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ClusterReadings
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.PointsOver
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSystems

/-!
# The points of representations over diagonals with several clusters

A point of representations over a diagonal of Hecke colours with several clusters is a map to a
prestack `W` from the formal neighbourhood of disjoint finite subsets of the curve, and of a tuple
of points in them for any labels that map to those of the target.  These points are natural.

## Main definitions and results

* `FurtherNotions.ClusterSet.toDisjoint`: the points over the disjoint subsets.
* `FurtherNotions.ClusterSet.underCluster`: those over the tuples, with
  `FurtherNotions.ClusterSet.precomp_underCluster` and `FurtherNotions.ClusterSet.underCluster_toDisjoint`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry
  LanglandsStatement SatakeTheory
open LanglandsSpectral (ranIncidencePoint)

noncomputable section

namespace FurtherNotions.ClusterSet

variable {m : ℕ} {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The outputs of diagonals see graphs. -/
theorem seesGraphs_diagonals (q : Diagonals.{u} m) : LanglandsTheory.SpectralFibration.SeesGraphs
    (outputSlot ((ColourMarks.besideAlong toColour).obj q)) :=
  seesGraphs_besideModule rfl

/-- The graphs of the sets of entries of the clusters count. -/
theorem seesOver_readClusters : SeesOver (W := W) (disjointRan.union X m)
    (ColourMarks.imageSpectral toColour X W)
    (readDeRham (readClusters X) (ColourMarks.imageSpectral_operations X W)) := by
  have h := seesPoints_readDeRham (ColourMarks.imageSpectral_operations (g := toColour) X W)
    (readClusters X ≫ Functor.whiskerLeft _
      (Functor.whiskerRight (disjointSubsets.union X m) uliftFunctor.{u + 1}))
    seesGraphs_diagonals ?_
  · exact (congrArg (SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) _)
      (readDeRham_map _ _ (disjointSubsets.union X m))).mpr h
  · intro p x _ hy
    obtain ⟨c, i, -, rfl⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_range_self i

variable (m) in
/-- **The points of representations over diagonals**, on the neighbourhoods of the clusters. -/
def toDisjoint : imagePoints (toColour.{u} (m := m)) (colourOperations X W) ⟶
    Prestack.dgPoints (disjointSpread X W m) :=
  pointOver (seesOver_readClusters X W)

variable (I : ClusterSet.{u} m)

/-- The graphs of these points count. -/
theorem seesOver_readLabels :
    SeesOver (W := W) (clusterTuples.toDisjoint X I ≫ disjointRan.union X m)
      (underSpectral toColour I X W)
      (readDeRham (readLabels X I) (underSpectral_operations toColour I X W)) := by
  have h := seesPoints_readDeRham (underSpectral_operations (toColour.{u} (m := m)) I X W)
    (readLabels X I ≫ Functor.whiskerLeft _ (Functor.whiskerRight
      (disjointMarks.entries X I ≫ disjointSubsets.union X m) uliftFunctor.{u + 1}))
    (fun x => seesGraphs_diagonals x.operation) ?_
  · exact (congrArg (SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) _)
      (readDeRham_map _ _ (disjointMarks.entries X I ≫ disjointSubsets.union X m))).mpr h
  · intro p x _ hy
    obtain ⟨c, i, -, rfl⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_range_self _

/-- The points on the neighbourhoods of the labels. -/
def underCluster : underPoints (toColour.{u} (m := m)) (colourOperations X W) I ⟶
    Prestack.dgPoints (clusterSpread X W I) :=
  pointOver (seesOver_readLabels X W I)

variable {I} {J : ClusterSet.{u} m} (f : I ⟶ J)

/-- The points with given labels are natural in the labels. -/
theorem precomp_readLabels : underPoints.precomp (colourOperations X W) f ≫
      readDeRham (readLabels X I) (underSpectral_operations toColour I X W) =
    readDeRham (readLabels X J) (underSpectral_operations toColour J X W) ≫
      Prestack.Hom.points (clusterTuples.diagonal X f) := by
  let d := underPoints.precomp (g := toColour.{u} (m := m)) (colourOperations X W) f
  have hI := underSpectral_operations (toColour.{u} (m := m)) I X W
  have hJ := underSpectral_operations (toColour.{u} (m := m)) J X W
  have hc : d ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (OperationUnder.precomp f) :=
    pullback.lift_fst _ _ _
  have hq : d ≫ underSpectral toColour I X W ≫ dgPointTuples X W =
      underSpectral toColour J X W ≫ dgPointTuples X W :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ dgPointTuples X W)
      (precomp_underSpectral X W f))
  have h₁ : (d ≫ pullback.fst _ _) ≫ nerveMap (besideUnder toColour I) =
      (d ≫ underSpectral toColour I X W ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) hI).trans (Category.assoc _ _ _).symm)
  have h₂ := (congrArg (· ≫ nerveMap (besideUnder toColour I)) hc).symm.trans (h₁.trans
    (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) hq))
  refine (comp_readDeRham _ hI d h₁).trans ((readDeRham_eq _ hc hq h₁ h₂).trans (Eq.trans ?_
    (readDeRham_map (readLabels X J) hJ (disjointMarks.diagonal X f)).symm))
  exact readDeRham_congr h₂ hJ fun v R x x' hx => Subtype.ext (funext fun i => hx _ _ rfl)

/-- They are natural in the labels. -/
theorem precomp_underCluster :
    underPoints.precomp (colourOperations X W) f ≫ underCluster X W I =
      underCluster X W J ≫ Prestack.dgPointsMap (clusterSpread.diagonal X W f) := by
  let d := underPoints.precomp (g := toColour.{u} (m := m)) (colourOperations X W) f
  have h₀ := seesOver_readLabels X W I
  have h₁ := h₀.restrict d
  have h₂ := h₁.congr (precomp_underSpectral X W f) (precomp_readLabels X W f)
  exact (pointOver_comp h₀ d h₁).symm.trans ((pointOver_congr (precomp_underSpectral X W f)
    (precomp_readLabels X W f) h₁ h₂).trans (pointOver_map (seesOver_readLabels X W J) _ _ h₂).symm)

variable (I)

/-- The sets of entries of the points with given labels are those of the tuple. -/
theorem readLabels_entries :
    readDeRham (readLabels X I) (underSpectral_operations toColour I X W) ≫
      Prestack.Hom.points (clusterTuples.toDisjoint X I) = underPoints.toImage _ I ≫
        readDeRham (readClusters X) (ColourMarks.imageSpectral_operations X W) := by
  let d := underPoints.toImage (g := toColour.{u} (m := m)) (colourOperations X W) I
  have hI := underSpectral_operations (toColour.{u} (m := m)) I X W
  have hS := ColourMarks.imageSpectral_operations (g := toColour.{u} (m := m)) X W
  have hc : d ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (OperationUnder.forget _ I) :=
    pullback.lift_fst _ _ _
  have h₁ : (d ≫ pullback.fst _ _) ≫ nerveMap (ColourMarks.besideAlong toColour) =
      (d ≫ ColourMarks.imageSpectral toColour X W ≫ dgPointTuples X W) ≫
        (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) hS).trans (Category.assoc _ _ _).symm)
  have h₂ := (congrArg (· ≫ nerveMap (ColourMarks.besideAlong toColour)) hc).symm.trans
    (h₁.trans (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) (Category.assoc _ _ _).symm))
  refine (readDeRham_map (readLabels X I) hI (disjointMarks.entries X I)).trans (Eq.symm ?_)
  refine (comp_readDeRham _ hS d h₁).trans ((readDeRham_eq _ hc (Category.assoc _ _ _).symm h₁
    h₂).trans (readDeRham_congr h₂ hI fun v R x x' hx => ?_))
  refine Subtype.ext (funext fun c => Subtype.ext ?_)
  obtain rfl : x = x' := Subtype.ext (funext fun i => hx i i rfl)
  exact image_labelUnder _ x.1 c.down

/-- They have the disjoint subsets of the points. -/
theorem underCluster_toDisjoint :
    underCluster X W I ≫ Prestack.dgPointsMap (clusterSpread.toDisjoint X W I) =
      underPoints.toImage _ I ≫ toDisjoint m X W := by
  have h₁ := (seesOver_readClusters (m := m) X W).restrict (underPoints.toImage _ I)
  have h₂ := h₁.congr rfl (readLabels_entries X W I).symm
  exact (pointOver_map (seesOver_readLabels X W I) _ rfl h₂).trans ((pointOver_congr rfl
    (readLabels_entries X W I) h₂ h₁).trans (pointOver_comp _ _ h₁))

end FurtherNotions.ClusterSet

end
