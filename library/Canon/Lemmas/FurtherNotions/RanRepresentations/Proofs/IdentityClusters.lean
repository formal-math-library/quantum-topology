import Canon.DerivedGeometry.PointsFamily
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.ClusterColours
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ClusterPoints
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.OperationGraphs
import Canon.Lemmas.FurtherNotions.RanRepresentations.VertexPoints

/-!
# Points of representations over the identity of a Hecke colour with several clusters

Over the identity of a Hecke colour the points of representations with given labels have the tuple
of the point.  So on the formal neighbourhood of this tuple they are the points by which sections
descend to the prestack of tuples with disjoint clusters and a map from their neighbourhood.

## Main results

* `FurtherNotions.ClusterSet.colourIdentity_underCluster`: the points.
* `FurtherNotions.ClusterSet.descends_underCluster`: sections descend.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite Simplicial CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SatakeTheory

noncomputable section

namespace FurtherNotions.ClusterSet

variable {m : ℕ} {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (I : ClusterSet.{u} m)

/-- The points over the identity of the colour. -/
abbrev colourIdentity : pointsAt X W I.identity ⟶
    underPoints (toColour.{u} (m := m)) (colourOperations X W) I :=
  identityUnder (g := toColour.{u} (m := m)) (colourOperations X W) I (0 : Fin 1)

variable {X I} in
/-- The points with given labels of a tuple over the identity are its points. -/
private theorem readElements_readLabels
    {a : (operationOver k (besideUnder toColour I) ⋙ heckeTupleFunctor X).Elements}
    (ha : a.1.1 = identityObject (g := toColour) I (0 : Fin 1))
    {s : (colourToHecke ⋙ heckeTupleFunctor X).Elements}
    (hs : (Functor.Elements.precomp (operationOver k (besideUnder toColour I))
      (heckeTupleFunctor X)).obj a = (Functor.Elements.precomp colourToHecke
        (heckeTupleFunctor X)).obj s)
    {y : (disjointMarks X I).toFunctor.Elements}
    (hy : (NatTrans.mapElements (colourTupleIso X).hom ⋙ Functor.Elements.precomp
      colourToFactorisation (operationTupleFunctor X)).obj s = (tupleElements I X).obj y) :
    (readElements (readLabels X I)).obj a = y := by
  obtain ⟨⟨c, R⟩, ⟨x⟩⟩ := a
  obtain rfl : c = identityObject (g := toColour) I (0 : Fin 1) := ha
  obtain ⟨⟨κ, R'⟩, ⟨x'⟩⟩ := s
  let κ' : ColourOperation.{u + 1} := besideOperation.obj I.identity
  obtain rfl : κ' = κ := ColourOperation.toWhole_injective
    (congrArg (fun e : (heckeTupleFunctor X).Elements => e.1.1) hs)
  obtain rfl : R = R' := congrArg (fun e : (heckeTupleFunctor X).Elements => e.1.2) hs
  obtain rfl : x = x' := congrArg ULift.down (eq_of_heq (Sigma.mk.inj hs).2)
  obtain ⟨S, y⟩ := y
  obtain rfl : R = S := congrArg (fun e : (operationTupleFunctor X).Elements => e.1.2) hy
  have h := congrArg ULift.down (eq_of_heq (Sigma.mk.inj hy).2)
  exact congrArg (Sigma.mk R) (Subtype.ext (funext fun i =>
    congrFun (congrArg Subtype.val h) i.down))

/-- Their spectral points. -/
private theorem colourIdentity_underSpectral :
    colourIdentity X W I ≫ underSpectral toColour I X W = TuplesAt.OverRan.spectralPoints W := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ColourMarks.imageSpectral toColour X W)
    (identityUnder_toImage (g := toColour.{u} (m := m)) (colourOperations X W) I
      (0 : Fin 1))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spectralPoint X W)
    (pullback.lift_snd _ _ _))

/-- **Over the identity of a colour** the points with given labels have the tuple of the point. -/
theorem colourIdentity_readLabels : colourIdentity X W I ≫
    readDeRham (readLabels X I) (underSpectral_operations toColour I X W) =
      (clusterTuplesAt I X).tuple W := by
  let d := colourIdentity X W I
  let σ : pointsAt X W I.identity ⟶ (colourTuples X).left :=
    (TuplesAt.toPoints W ≫ besidePoints X W) ≫ keptPointTuple X W
  have hσ' : σ ≫ colourTuples.toOperationTuples X =
      TuplesAt.toPoints W ≫ (representationPoints X W).hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (keptPointTuple_toOperationTuples X W)).trans ((Category.assoc _ _ _).trans
        (congrArg (TuplesAt.toPoints W ≫ ·) ?_)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (representationPoints X W).hom)
      (pullback.lift_snd _ _ _)).trans (Category.id_comp _))
  have hσ : d ≫ underSpectral toColour I X W ≫ dgPointTuples X W = σ ≫ colourTuples.toHecke X := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ dgPointTuples X W)
      (colourIdentity_underSpectral X W I)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·)
      (pullback.lift_fst_assoc _ _ _ _)).trans ?_)
    simp only [representationPoints.toSpectral, representationPointsToLocalSystemPoints_hom, σ,
      TuplesAt.toPoints, Category.assoc]
  have hc : d ≫ pullback.fst _ _ =
      SSet.const (nerveEquiv.symm (identityObject (g := toColour.{u} (m := m)) I (0 : Fin 1))) :=
    pullback.lift_fst _ _ _
  have h : (d ≫ pullback.fst _ _) ≫ nerveMap (besideUnder toColour I) =
      (d ≫ underSpectral toColour I X W ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·)
      (underSpectral_operations toColour I X W)).trans (Category.assoc _ _ _).symm)
  refine (comp_readDeRham _ _ d h).trans (deRham_hom_ext ?_ fun v => ?_)
  · refine (readDeRham_proj _ _).trans (Eq.trans ?_ ((clusterTuplesAt I X).tuple_proj W).symm)
    refine (congrArg (· ≫ heckeTuples.toAlgebras X) (Category.assoc _ _ _).symm).trans
      (dgPointTuples_algebras.trans (congrArg (· ≫ toAnimated k) ?_))
    exact (congrArg (· ≫ pullback.snd _ _) (colourIdentity_underSpectral X W I)).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_algebras X W)))
  · refine (congrArg (fun f : pointsAt X W I.identity ⟶ _ => nerveEquiv (f.app _ v))
      (readDeRham_elements _ h)).trans ?_
    refine readElements_readLabels (s := nerveEquiv ((σ ≫ pullback.snd _ _).app _ v)) ?_ ?_ ?_
    · exact (congrArg (fun f : pointsAt X W I.identity ⟶ nerve (_ × CommAlgCat.{u} k) =>
        (nerveEquiv (f.app _ v)).1) (OutputReading.elements_π h)).trans
          (congrArg (fun f : pointsAt X W I.identity ⟶ nerve _ => nerveEquiv (f.app _ v)) hc)
    · exact congrArg (fun f : pointsAt X W I.identity ⟶ nerve (heckeTupleFunctor X).Elements =>
        nerveEquiv (f.app _ v)) ((OutputReading.elements_precomp h).trans
          ((congrArg (· ≫ pullback.snd _ _) hσ).trans ((Category.assoc _ _ _).trans
            (congrArg (σ ≫ ·) (pullback.lift_snd _ _ _)))))
    · have e : (clusterTuplesAt I X).tuple W ≫ deRhamElements _ ≫ nerveMap (tupleElements I X) =
          (TuplesAt.toPoints W ≫ (representationPoints X W).hom) ≫ pullback.snd _ _ :=
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pullback.snd _ _) ((clusterTuplesAt I X).tuple_toTuples W)))
      exact congrArg (fun f : pointsAt X W I.identity ⟶ nerve (operationTupleFunctor X).Elements =>
        nerveEquiv (f.app _ v)) ((congrArg (σ ≫ ·) (pullback.lift_snd _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) hσ').trans e.symm)))

/-- **The points over the identity of a colour**, on the neighbourhoods of their tuples. -/
theorem colourIdentity_underCluster : colourIdentity X W I ≫ underCluster X W I =
    (clusterTuplesAt I X).toDgPoints W ≫
      Prestack.dgPointsMap ((clusterOverRan I X).toSpreadOver W) := by
  have h₁ := (seesOver_readLabels X W I).restrict (colourIdentity X W I)
  have h₂ := h₁.congr (colourIdentity_underSpectral X W I) (colourIdentity_readLabels X W I)
  exact (pointOver_comp _ _ h₁).symm.trans ((pointOver_congr (colourIdentity_underSpectral X W I)
    (colourIdentity_readLabels X W I) h₁ h₂).trans
      ((clusterOverRan I X).toDgPoints_toSpreadOver h₂).symm)

/-- **Sections over the points over the identity of a colour descend** to the disjoint locus. -/
theorem descends_underCluster {S Y : SSet.{u + 1}} [SSet.Quasicategory S] {q : Y ⟶ S}
    (hq : SSet.InnerFibration q) (w : DGAlgebra k ⟶ S) :
    MarkedPair.Descends q (Prestack.dgPoints.algebra (clusterSpread X W I) ≫ w)
      (colourIdentity X W I ≫ underCluster X W I) := by
  have := (clusterOverRan I X).isIso_toSpreadOver W
  have : IsIso (Prestack.dgPointsMap ((clusterOverRan I X).toSpreadOver W)) :=
    inferInstanceAs (IsIso ((Prestack.dgPointsFunctor k).map _))
  have h := (clusterTuplesAt I X).descends_toDgPoints W hq w
  rw [← Prestack.dgPointsMap_algebra ((clusterOverRan I X).toSpreadOver W), Category.assoc] at h
  rw [colourIdentity_underCluster]
  have h' : MarkedPair.Descends q (Prestack.dgPoints.algebra _ ≫ w)
      (Prestack.dgPointsMap ((clusterOverRan I X).toSpreadOver W)) :=
    MarkedPair.descends_of_isIso hq _
  exact h'.comp h

end FurtherNotions.ClusterSet

end
