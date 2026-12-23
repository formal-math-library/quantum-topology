import Canon.Lemmas.FurtherNotions.RanFactorisation.Proofs.OutputPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanEdges

/-!
# Sheaves over families of disjoint subsets as families of representations

A quasi-coherent sheaf over families of disjoint finite subsets of a curve gives representations for
the Hecke colours whose labels lie over these clusters.  Exterior products and restrictions along
unions of sheaves become those of representations: the family of representations is that of the
sheaves on `W_Ran`, with their factorisation.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2 and 4.2.

## Main definitions and results

* `FurtherNotions.LabelledOperad.toRepresentations`: the map of families.
* `FurtherNotions.LabelledOperad.isCoCartesianEdge_toRepresentations`: it keeps coCartesian edges.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.RelativeNerve LanglandsStatement SatakeTheory

noncomputable section

namespace FurtherNotions.LabelledOperad

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points on the neighbourhoods of clusters, as a family over the numbers of these. -/
def toDisjointSpreads :
    overSimplices (toOperation X W ≫ largeNerveMap output) ⟶ disjointSpreads X W where
  app m := toDisjoint X W m
  naturality _ _ g := toDisjoint_naturality X W g

/-- The points of representations as points over families of disjoint subsets. -/
def toValueFamily :
    points X W ⟶ valueFamily ClusterOperad.output.{u} (disjointSpreads X W) :=
  let σ := (sectionsEquiv _ _).symm (toDisjointSpreads X W)
  pullback.lift (toOperation X W ≫ nerveMap (KeptOperation.toWhole positions ⋙
    InfinityCat.Operation.along toClusters ClusterOperad.toFinPtd)) σ.1 σ.2.symm

theorem toValueFamily_index : toValueFamily X W ≫ valueFamily.index _ _ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole positions ⋙
      InfinityCat.Operation.along toClusters ClusterOperad.toFinPtd) :=
  pullback.lift_fst _ _ _

theorem toValueFamily_base :
    toValueFamily X W ≫ valueFamily.base _ (disjointSpreads.algebra X W) =
      pullback.snd _ _ ≫ colourAlgebras X W := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans
    (sectionsEquiv_desc (disjointSpreads.algebra X W) _ fun m => ?_)
  rw [Equiv.apply_symm_apply]
  exact (pointOver_algebra (seesOver_subsetsOver X W m)).trans ((Category.assoc _ _ _).trans
    (congrArg (overObjForget ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_algebras X W)))))

/-- **Sheaves over families of disjoint subsets as families of representations** over colours with
labels of the points. -/
def toRepresentations :
    pullback (nerveMap toClusters.{u}) (disjointFamily.proj X W) ⟶ representationFamily X W :=
  correspondenceFamily.span positions (moduleFamilyProj k) (toValueFamily X W)
    (toValueFamily_index X W) (toValueFamily_base X W)

/-- It lies over the colours. -/
theorem toRepresentations_proj : toRepresentations X W ≫ representationFamily.proj X W =
    pullback.fst _ _ ≫ nerveMap toColours.{u} :=
  rfl

/-- **It keeps exterior products and restrictions along unions.** -/
theorem isCoCartesianEdge_toRepresentations [CharZero k]
    {e : (pullback (nerveMap toClusters.{u}) (disjointFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.fst (nerveMap toClusters.{u}) (disjointFamily.proj X W)) e) :
    IsCoCartesianEdge (representationFamily.proj X W) ((toRepresentations X W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_span positions
    (valueFamily.leftFibrations_lift _ _ (disjointSpreads.leftFibrations_algebra X W))
    (valueFamily.liftsAlongOutputs _ ClusterOperad.output_map_eq)
    (LanglandsSpectral.leftFibrations_dgPointsOver X W)
    (LanglandsSpectral.liftsAlongOutputs_representationPoints X W) hm.1
    (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm) (toValueFamily X W)
    (toValueFamily_index X W) (toValueFamily_base X W) he

end FurtherNotions.LabelledOperad

end
