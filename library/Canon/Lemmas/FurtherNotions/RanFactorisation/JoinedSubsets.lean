import Canon.Lemmas.FurtherNotions.RanFactorisation.ClusterOperad
import Canon.Lemmas.FurtherNotions.RanFactorisation.SmallerSubsets
import Canon.Lemmas.FurtherNotions.RanRepresentations.DisjointSubsets

/-!
# Joining disjoint finite subsets of a curve

Along a partial surjection of clusters, families of pairwise disjoint finite subsets of a curve are
joined, and the points of the prestacks `W_Ran` over them restrict.

## Main definitions

* `FurtherNotions.disjointSubsets.join`: the families of unions.
* `FurtherNotions.disjointSpreads`: the prestacks `W_Ran` over families of pairwise disjoint subsets,
  with these restrictions.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement SatakeTheory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {l m n : ClusterNumber.{u}}

namespace disjointSubsets

/-- The unions of the subsets of the clusters that go to the same one. -/
def join (p : m ⟶ n) :
    (disjointSubsets X m.last).toFunctor ⟶ (disjointSubsets X n.last).toFunctor where
  app R := ↾fun S => ⟨fun d => ⟨⋃ c : {c : Labels.{u} m.last // p.GoesTo c.down d.down},
    (S.1 c.1).1, Set.finite_iUnion fun c => (S.1 c.1).2.1, have ⟨c, hc⟩ := p.exists_goesTo d.down
    Set.nonempty_iUnion.2 ⟨⟨⟨c⟩, hc⟩, (S.1 ⟨c⟩).2.2⟩⟩, by
      intro d d' h x hx y hy
      obtain ⟨⟨c, hc⟩, hx⟩ := Set.mem_iUnion.1 hx
      obtain ⟨⟨c', hc'⟩, hy⟩ := Set.mem_iUnion.1 hy
      refine S.2 c c' ?_ x hx y hy
      rintro rfl
      exact h (ULift.ext _ _ (p.eq_of_goesTo hc hc'))⟩
  naturality R R' f := by
    ext S
    exact Subtype.ext (funext fun d => Subtype.ext
      (Set.image_iUnion (f := (Prestack.algebraPoints X).map f)).symm)

variable (m) in
theorem join_id : join X (𝟙 m) = 𝟙 _ := by
  ext R S
  refine Subtype.ext (funext fun d => Subtype.ext (Set.ext fun x => Set.mem_iUnion.trans ⟨?_, ?_⟩))
  · rintro ⟨⟨c, hc⟩, hx⟩
    obtain rfl : c = d := ULift.ext _ _ hc
    exact hx
  · exact fun hx => ⟨⟨d, rfl⟩, hx⟩

theorem join_comp (p : l ⟶ m) (q : m ⟶ n) : join X (p ≫ q) = join X p ≫ join X q := by
  ext R S
  refine Subtype.ext (funext fun e => Subtype.ext (Set.ext fun x => Set.mem_iUnion.trans ⟨?_, ?_⟩))
  · rintro ⟨⟨c, d, hc, hd⟩, hx⟩
    exact Set.mem_iUnion.2 ⟨⟨⟨d⟩, hd⟩, Set.mem_iUnion.2 ⟨⟨c, hc⟩, hx⟩⟩
  · intro hx
    obtain ⟨⟨d, hd⟩, hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨⟨c, hc⟩, hx⟩ := Set.mem_iUnion.1 hx
    exact ⟨⟨c, d.down, hc, hd⟩, hx⟩

/-- The union of the unions is contained in the one of the given subsets. -/
theorem union_join (p : m ⟶ n) (R : CommAlgCat.{u} k)
    (S : (disjointSubsets X m.last).toFunctor.obj R) :
    ((union X n.last).app R ((join X p).app R S)).1 ⊆ ((union X m.last).app R S).1 :=
  Set.iUnion_subset fun _ => Set.iUnion_subset fun c => Set.subset_iUnion_of_subset c.1 le_rfl

end disjointSubsets

/-- **The prestacks over families of disjoint subsets**, with the restrictions along unions. -/
def disjointSpreads : ClusterNumber.{u} ⥤ SSet.{u + 1} where
  obj m := Prestack.dgPoints (disjointSpread X W m.last)
  map p := Prestack.dgPointsMap (spreadOver.shrink W (disjointSubsets.join X p)
    (disjointSubsets.union_join X p))
  map_id m := (congrArg Prestack.dgPointsMap (spreadOver.shrink_id W
    (disjointSubsets.join_id X m) _)).trans (Prestack.dgPointsMap_id _)
  map_comp p q := (congrArg Prestack.dgPointsMap (spreadOver.shrink_comp W
    (disjointSubsets.join_comp X p q).symm _ _ _).symm).trans (Prestack.dgPointsMap_comp _ _)

end FurtherNotions

end
