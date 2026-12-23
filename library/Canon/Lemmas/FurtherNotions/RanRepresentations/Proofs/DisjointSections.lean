import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.IdentityClusters
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ReadingEquivalence
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.UniversalFamily
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects

/-!
# Sheaves over disjoint finite subsets are limits of the family of representations

The prestack `W` spread over the families of disjoint finite subsets of a curve has as points such a
family with a map to `W` from the de Rham stack of the formal neighbourhood of its union.  The
quasi-coherent sheaves on it are the limit of the family of representations over the Hecke colours
whose labels lie over the clusters: a sheaf is determined by its restrictions to the disjoint loci
in the powers of the curve, along diagonals.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2 and 4.2.

## Main definitions and results

* `FurtherNotions.ClusterSet.sections`: the sections of a sheaf.
* `FurtherNotions.ClusterSet.isEquivalence_sections`: every section is one of a unique sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory

noncomputable section

namespace FurtherNotions.ClusterSet

variable {k : Type u} [Field k] [CharZero k] (m : ℕ) (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

omit [CharZero k] in
/-- The points of representations over diagonals. -/
def targetPoints : TargetPoints (toDisjoint m X W) (toDisjointSpread X W m) where
  map I := underCluster X W I
  precomp_map f := precomp_underCluster X W f
  map_desc I := underCluster_toDisjoint X W I

/-- The colours have one position. -/
theorem hasOnePosition : HasOnePosition (toColour.{u} (m := m) ⋙ FactorisationOperad.toFinPtd) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

omit [CharZero k] in
/-- The points of representations over diagonals keep the dg algebras. -/
theorem toDisjoint_algebra : toDisjoint m X W ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ colourAlgebras X W :=
  (pointOver_algebra _).trans ((Category.assoc _ _ _).trans
    (congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_algebras X W)))

/-- The values of a sheaf over disjoint subsets at the Hecke colours with these clusters. -/
def clusterReading : (Prestack.QCoh (disjointSpread X W m) : SSet.{u + 1}) ⊗
    nerve (ClusterSet.{u} m) ⟶ representationFamily X W :=
  reading (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra _) (hasOnePosition m) (toDisjoint m X W) (toDisjoint_algebra m X W)

/-- They are coCartesian sections. -/
private theorem exists_sections :
    ∃ R : (Prestack.QCoh (disjointSpread X W m) : SSet.{u + 1}) ⟶ MarkedPair.sectionsOver
      (representationFamily.proj X W) (nerveMap (toColour.{u} (m := m))),
        nerve (ClusterSet.{u} m) ◁ R ≫ MarkedPair.familyOver _ _ =
          (β_ _ _).hom ≫ clusterReading m X W := by
  have := quasicategory_dgAlgebra k
  refine MarkedPair.exists_hom_sectionsAt _ ?_ fun e y => ?_
  · rw [MarkedPair.baseAt_fst]
    rfl
  · exact isCoCartesianEdge_reading (hasOnePosition m)
      (toDisjoint_algebra m X W) (leftFibrations_dgPointsOver X W)
      (liftsAlongOutputs_representationPoints X W) (isCoCartesianFibration_moduleFamilyProj k)
      (hasPartitionExtensions_of_isCoCartesianFamily (isCoCartesianFamily_moduleFamilyProj k)) y e

/-- **The sections of the family of representations of a sheaf over disjoint subsets.** -/
def sections : (Prestack.QCoh (disjointSpread X W m) : SSet.{u + 1}) ⟶
    MarkedPair.sectionsOver (representationFamily.proj X W) (nerveMap (toColour.{u} (m := m))) :=
  (exists_sections m X W).choose

/-- Their values. -/
theorem sections_family : nerve (ClusterSet.{u} m) ◁ sections m X W ≫ MarkedPair.familyOver _ _ =
    (β_ _ _).hom ≫ clusterReading m X W :=
  (exists_sections m X W).choose_spec

/-- **Sheaves over disjoint subsets are the limit of the family of representations**. -/
theorem isEquivalence_sections : IsEquivalence (sections m X W) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints (disjointSpread X W m)
  refine isEquivalence_of_reading (targetPoints m X W).labelledPoints
    (hasOnePosition m) (toDisjoint_algebra m X W)
    (isCoCartesianFibration_moduleFamilyProj k) (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_representationPoints X W)
    (hasPartitionExtensions_of_isCoCartesianFamily (isCoCartesianFamily_moduleFamilyProj k))
    (isDiscreteLeftFibration_toDisjointSpread X W) (exists_isInitial_toDisjointSpread X W)
    (fun I => ?_) (sections_family m X W)
  obtain ⟨t, ht, h⟩ := (targetPoints m X W).exists_isIso_toReplacement (d := I)
    (r := (0 : Fin 1)) fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hq := (isCoCartesianFibration_moduleFamilyProj k).1
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have hb : replacement.levelBase (toDisjointSpread X W m)
      (lift (Prestack.dgPoints.algebra (disjointSpread X W m)) (SSet.const (NFin.pt 1)))
        (ULiftHom.objUp I) =
        Prestack.dgPoints.algebra (clusterSpread X W I) ≫
          lift (𝟙 _) (SSet.const (NFin.pt 1)) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
    refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ (SSet.comp_const _ _))
    exact Prestack.dgPointsMap_algebra _
  have h' := descends_underCluster X W I hq (lift (𝟙 _) (SSet.const (NFin.pt 1)))
  rw [← hb] at h'
  exact ⟨_, h, h'.comp (MarkedPair.descends_of_isIso hq t)⟩

end FurtherNotions.ClusterSet

end
