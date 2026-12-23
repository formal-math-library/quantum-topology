import Canon.Lemmas.FurtherNotions.RanFactorisation.ConstantReading
import Canon.Lemmas.FurtherNotions.RanFactorisation.ClusterFibre
import Canon.Lemmas.FurtherNotions.RanFactorisation.Proofs.LabelledSheaves
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ClusterPoints

/-!
# The points of representations over one set of clusters

Over the sets of labels of one set of clusters the points of representations have, by the map of
families, the same maps from the neighbourhoods of the clusters as by their diagonals.

## Main definitions and results

* `FurtherNotions.LabelledOperad.atCluster`: the sets of labels over one set of clusters.
* `FurtherNotions.LabelledOperad.imagePointsSpan_atCluster`: the points.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.RelativeNerve LanglandsStatement SatakeTheory

noncomputable section

namespace FurtherNotions.LabelledOperad

variable (m : ℕ)

/-- The sets of labels over one set of clusters. -/
def atCluster : ClusterSet.{u} m ⥤ LabelledOperad.{u} where
  obj I := ⟨FinPtd.of 1, fun _ => m, fun _ => I⟩
  map φ := ⟨ClusterSet.diagonal φ, fun _ _ a a' _ _ => Subsingleton.elim (α := Fin 1) a a'⟩
  map_id I := Subtype.ext (ClusterSet.toColour.map_id I)
  map_comp φ ψ := Subtype.ext (ClusterSet.toColour.map_comp φ ψ)

variable {m} in
/-- Maps of labels do not change the clusters. -/
theorem toClusters_atCluster {I J : ClusterSet.{u} m} (φ : I ⟶ J) :
    toClusters.map ((atCluster m).map φ) = 𝟙 (ClusterOperad.single m) := by
  refine ClusterOperad.Hom.ext rfl (funext fun c => ?_)
  obtain ⟨⟨b, j⟩, rfl⟩ := exists_cluster_eq (X := (atCluster m).obj J) c
  obtain ⟨⟨a, i⟩, hi⟩ := exists_goesTo ((atCluster m).map φ) ⟨b, j⟩
  refine (origin_cluster hi).trans ?_
  obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
  exact congrArg (Sigma.mk a) ((congrFun φ.2.2 i).symm.trans (congrArg J.cluster hi.choose_spec))

/-- The clusters are constant. -/
theorem atCluster_toClusters : atCluster.{u} m ⋙ toClusters =
    (Functor.const _).obj (ClusterOperad.single m) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ => heq_of_eq (toClusters_atCluster φ)

/-- The kept operations of diagonals. -/
abbrev diagonalKept : ClusterSet.Diagonals.{u} m ⥤ KeptOperation positions.{u} :=
  imageKept (atCluster m) positions

variable {m} in
/-- The clusters of their outputs do not change. -/
theorem output_diagonalKept {q q' : ClusterSet.Diagonals.{u} m} (f : q ⟶ q') :
    output.map ((diagonalKept m).map f) = 𝟙 (⟨m⟩ : ClusterNumber.{u}) := by
  refine ClusterNumber.Hom.ext (funext fun c => funext fun d => propext ?_)
  have h : ClusterOperad.Hom.origin (toClusters.map ((atCluster m).map f.post)) = id :=
    congrArg ClusterOperad.Hom.origin (toClusters_atCluster f.post)
  have hr : q.root = q'.root := Subsingleton.elim (α := Fin 1) _ _
  refine (iff_of_eq (congrArg (· = _) (congrFun h _))).trans ⟨fun e => ?_, fun e => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj e).2
  · exact Sigma.ext hr (heq_of_eq e)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points of representations over diagonals, with their kept operations. -/
abbrev diagonalPoints :
    imagePoints (ClusterSet.toColour.{u} (m := m)) (colourOperations X W) ⟶ points X W :=
  imagePointsKept (atCluster m) positions

theorem diagonalPoints_operation : diagonalPoints m X W ≫ toOperation X W =
    pullback.fst _ _ ≫ nerveMap (diagonalKept m) :=
  pullback.lift_fst _ _ _

theorem diagonalPoints_output : diagonalPoints m X W ≫ toOperation X W ≫ largeNerveMap output =
    SSet.const (Monadicity.objVertex (⟨m⟩ : ClusterNumber.{u})) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (diagonalPoints_operation m X W)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (nerveMap_largeNerveMap (fun _ => rfl) fun f =>
    (Category.comp_id _).trans (output_diagonalKept f))).trans (SSet.comp_const _ _)

/-- The points over the clusters. -/
abbrev clusterPoints : imagePoints (ClusterSet.toColour.{u} (m := m)) (colourOperations X W) ⟶
    overPoints X W ⟨m⟩ :=
  constantOver (diagonalPoints_output m X W) ≫ overObjMap _ _ _

theorem clusterPoints_spectral : clusterPoints m X W ≫ spectralOver X W ⟨m⟩ =
    ColourMarks.imageSpectral ClusterSet.toColour X W := by
  change diagonalPoints m X W ≫ toSpectral X W = _
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))

/-- Their subsets are the sets of entries of the clusters. -/
theorem clusterPoints_subsets : clusterPoints m X W ≫ subsetsOver X W ⟨m⟩ =
    readDeRham (ClusterSet.readClusters X) (ColourMarks.imageSpectral_operations X W) := by
  let s := clusterPoints m X W
  have hm := spectralOver_operations X W ⟨m⟩
  have hS := ColourMarks.imageSpectral_operations (g := ClusterSet.toColour.{u} (m := m)) X W
  have hq : s ≫ spectralOver X W ⟨m⟩ ≫ dgPointTuples X W =
      ColourMarks.imageSpectral ClusterSet.toColour X W ≫ dgPointTuples X W :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (clusterPoints_spectral m X W))
  have hc : s ≫ overChains output ⟨m⟩ (toOperation X W) = pullback.fst _ _ ≫ nerveMap
      ((diagonalKept m).toCostructuredArrow output ⟨m⟩ (fun _ => eqToHom rfl) fun f =>
        (Category.comp_id _).trans (output_diagonalKept f)) :=
    constantOver_overChains (fun _ => rfl) _ (diagonalPoints_operation m X W) _
  have h₁ : (s ≫ overChains output ⟨m⟩ (toOperation X W)) ≫
      nerveMap (CostructuredArrow.proj output ⟨m⟩ ⋙ toHecke) =
        (s ≫ spectralOver X W ⟨m⟩ ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hm).trans (Category.assoc _ _ _).symm)
  have h₂ := (congrArg (· ≫ nerveMap (CostructuredArrow.proj output ⟨m⟩ ⋙ toHecke)) hc).symm.trans
    (h₁.trans (congrArg (· ≫ (heckeTuples X).hom ≫ fst _ _) hq))
  refine (comp_readDeRham _ hm s h₁).trans ((readDeRham_eq _ hc hq h₁ h₂).trans
    (readDeRham_congr h₂ hS fun v R x x' hx => ?_))
  obtain rfl : x = x' := Subtype.ext (funext fun i => hx i i rfl)
  exact Subtype.ext (funext fun d => Subtype.ext rfl)

/-- **They are the points over the disjoint subsets.** -/
theorem clusterPoints_toDisjoint :
    clusterPoints m X W ≫ toDisjoint X W ⟨m⟩ = ClusterSet.toDisjoint m X W := by
  have h₁ := (seesOver_subsetsOver X W ⟨m⟩).restrict (clusterPoints m X W)
  exact (pointOver_comp _ _ h₁).symm.trans (pointOver_congr (clusterPoints_spectral m X W)
    (clusterPoints_subsets m X W) h₁ (ClusterSet.seesOver_readClusters X W))

/-- **The map of families has these points** over one set of clusters. -/
theorem imagePointsSpan_atCluster :
    (imagePointsSpan (atCluster m) positions (toValueFamily X W) (toValueFamily_index X W) ≫
      constantPoints (atCluster_toClusters m) (ClusterOperad.eq_zero m) _) ≫
        disjointFamily.identityPoints X W m = ClusterSet.toDisjoint m X W := by
  have := mono_valueIncl (disjointSpreads X W) ⟨m⟩
  refine (cancel_mono (Monadicity.valueIncl (disjointSpreads X W) ⟨m⟩)).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (valueFamily.value_valueIncl ClusterOperad.output (disjointSpreads X W)
      (Operation.identity (ClusterOperad.single.{u} m) (0 : Fin 1))))).trans ?_
  have h := comp_sectionsEquiv_symm (toDisjointSpreads X W) (diagonalPoints m X W)
    (diagonalPoints_output m X W)
  rw [← clusterPoints_toDisjoint]
  refine Eq.trans ?_ h
  simp only [Category.assoc, constantPoints, imagePointsSpan, pullback.lift_snd_assoc]
  exact congrArg (diagonalPoints m X W ≫ ·) (pullback.lift_snd _ _ _)

end FurtherNotions.LabelledOperad

end
