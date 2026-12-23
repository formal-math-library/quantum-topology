import Canon.Lemmas.FurtherNotions.RanFactorisation.Proofs.OutputSubsets
import Canon.Lemmas.FurtherNotions.RanRepresentations.SubsetGraphs

/-!
# The points of representations over the clusters of outputs

A point of representations over an operation with labels and clusters is a map to a prestack `W`
from the formal neighbourhood of the disjoint finite subsets of the clusters of its output.  The
points restrict along unions of clusters and parts of the operation.

## Main definitions and results

* `FurtherNotions.LabelledOperad.toDisjoint`: the points over the disjoint subsets.
* `FurtherNotions.LabelledOperad.toDisjoint_naturality`: they restrict along maps of clusters.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory DerivedGeometry InfinityCat
  InfinityCat.RelativeNerve LanglandsStatement SatakeTheory ClassicalLanglands Opposite
open LanglandsSpectral (ranIncidencePoint)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace FurtherNotions.LabelledOperad

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points of representations over the colours of operations with labels and clusters. -/
abbrev points : SSet.{u + 1} :=
  pullback (nerveMap (KeptOperation.toKept positions.{u})) (colourOperations X W)

/-- Their operations. -/
abbrev toOperation : points X W ⟶ nerve (KeptOperation positions.{u}) :=
  pullback.fst _ _

/-- The points, as spectral points. -/
abbrev toSpectral :
    points X W ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  pullback.snd _ _ ≫ spectralPoint X W

theorem toSpectral_operations : toOperation X W ≫ nerveMap toHecke =
    (toSpectral X W ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap besideModule)
    pullback.condition).trans ((Category.assoc _ _ _).trans
      ((congrArg (pullback.snd _ _ ≫ ·) (spectralPoint_operations X W).symm).trans ?_)))
  simp only [Category.assoc]
  rfl

variable (m : ClusterNumber.{u})

/-- The points with a map of the clusters of their last output. -/
abbrev overPoints : SSet.{u + 1} :=
  overObj (toOperation X W ≫ largeNerveMap output) m

/-- The points, as spectral points. -/
abbrev spectralOver :
    overPoints X W m ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
  overObjForget ≫ toSpectral X W

theorem spectralOver_operations :
    overChains output m (toOperation X W) ≫ nerveMap (CostructuredArrow.proj output m ⋙ toHecke) =
      (spectralOver X W m ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap toHecke)
    (overChains_forget (toOperation X W))).trans ((Category.assoc _ _ _).trans
      ((congrArg (overObjForget ≫ ·) (toSpectral_operations X W)).trans ?_)))
  simp only [Category.assoc]

/-- Their subsets. -/
def subsetsOver : overPoints X W m ⟶ (disjointRan X m.last).points :=
  readDeRham (readSubsets X m) (spectralOver_operations X W m)

/-- The graphs of their subsets count. -/
theorem seesOver_subsetsOver :
    SeesOver (disjointRan.union X m.last) (spectralOver X W m) (subsetsOver X W m) := by
  have h := seesPoints_readDeRham (spectralOver_operations X W m)
    (readSubsets X m ≫ Functor.whiskerLeft _
      (Functor.whiskerRight (disjointSubsets.union X m.last) uliftFunctor.{u + 1}))
    (fun _ => seesGraphs_besideModule rfl) ?_
  · exact (congrArg (SeesPoints (T := (Prestack.ranSpace X).obj) (ranIncidencePoint X) _)
      (readDeRham_map _ _ (disjointSubsets.union X m.last))).mpr h
  · intro p x _ hy
    obtain ⟨d, i, -, rfl⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_range_self i

/-- **The points on the neighbourhoods of the clusters.** -/
def toDisjoint : overPoints X W m ⟶ Prestack.dgPoints (disjointSpread X W m.last) :=
  pointOver (seesOver_subsetsOver X W m)

variable {m} {n : ClusterNumber.{u}}

/-- The subsets are joined along maps of clusters. -/
theorem subsetsOver_join (g : m ⟶ n) :
    (overSimplices (toOperation X W ≫ largeNerveMap output)).map g ≫ subsetsOver X W n =
      subsetsOver X W m ≫
        Prestack.Hom.points ((functorDeRham k).map (disjointSubsets.join X g)) := by
  let d := (overSimplices (toOperation X W ≫ largeNerveMap output)).map g
  have hm := spectralOver_operations X W m
  have hn := spectralOver_operations X W n
  have hc : d ≫ overChains output n (toOperation X W) =
      overChains output m (toOperation X W) ≫ nerveMap (CostructuredArrow.map g) :=
    overSimplices_map_overChains _ g
  have h₁ : (d ≫ overChains output n (toOperation X W)) ≫
      nerveMap (CostructuredArrow.proj output n ⋙ toHecke) =
        (d ≫ spectralOver X W n ≫ dgPointTuples X W) ≫ (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) hn).trans (Category.assoc _ _ _).symm)
  have h₂ := (congrArg (· ≫ nerveMap (CostructuredArrow.proj output n ⋙ toHecke)) hc).symm.trans h₁
  refine (comp_readDeRham _ hn d h₁).trans ((readDeRham_eq _ hc rfl h₁ h₂).trans (Eq.trans ?_
    (readDeRham_map (readSubsets X m) hm (disjointSubsets.join X g)).symm))
  refine readDeRham_congr h₂ hm fun v R x x' hx => ?_
  obtain rfl : x = x' := Subtype.ext (funext fun i => hx i i rfl)
  refine Subtype.ext (funext fun e => Subtype.ext (Set.ext fun y => ⟨?_, ?_⟩))
  · rintro ⟨i, ⟨c, hc, he⟩, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨⟨c⟩, he⟩, i, hc, rfl⟩
  · intro hy
    obtain ⟨⟨⟨c⟩, he⟩, i, hc, rfl⟩ := Set.mem_iUnion.1 hy
    exact ⟨i, ⟨c, hc, he⟩, rfl⟩

/-- **The points restrict along unions of clusters.** -/
theorem toDisjoint_naturality (g : m ⟶ n) :
    (overSimplices (toOperation X W ≫ largeNerveMap output)).map g ≫ toDisjoint X W n =
      toDisjoint X W m ≫ (disjointSpreads X W).map g := by
  have h₁ := (seesOver_subsetsOver X W n).restrict
    ((overSimplices (toOperation X W ≫ largeNerveMap output)).map g)
  have h₂ := h₁.congr (P' := spectralOver X W m) rfl (subsetsOver_join X W g)
  exact (pointOver_comp _ _ h₁).symm.trans ((pointOver_congr rfl (subsetsOver_join X W g) h₁
    h₂).trans (pointOver_shrink (disjointSubsets.join X g) (disjointSubsets.union_join X g)
      (seesOver_subsetsOver X W m) h₂).symm)

end FurtherNotions.LabelledOperad

end
