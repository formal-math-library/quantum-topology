/-
Charts with convex domains may be added to an atlas of an oriented bifold with a metric.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.SmallCharts
import Canon.Lemmas.Supplements.InstantonWeb.Restriction

/-!
# Adding charts with convex domains

The restrictions of the charts of an oriented bifold atlas to small balls cover the bifold.  With
the given charts they are an oriented atlas again, and a metric extends to it.

## Main result

* `InstantonWeb.BifoldAtlas.IsOriented.exists_joint_convex`: the joint atlas.
-/

open scoped Manifold ContDiff
open Set Supplements

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {n : ℕ} {A : BifoldAtlas n I M S}

/-- **Charts with convex domains may be added** to an oriented atlas with a metric. -/
theorem BifoldAtlas.IsOriented.exists_joint_convex (ho : A.IsOriented) (g : BifoldMetric A) :
    ∃ (A' : BifoldAtlas n I M S) (h : A'.IsJoined A) (h' : A.IsJoined A') (g' : BifoldMetric A'),
      (∀ i, Convex ℝ (A'.domain i)) ∧ (A'.joint A h h').IsOriented ∧ g'.Agrees h h' g := by
  obtain ⟨A', f, hf, hA'⟩ := A.exists_isRestriction_convex
  have hA : A.IsRestriction A id := fun _ => ⟨subset_rfl, fun _ _ => rfl⟩
  have h := joint_isRestriction hf hA (h := A.exists_lift) (h' := A.exists_lift)
  exact ⟨A', _, _, restrictedMetric hf g, hA', isOriented_of_isRestriction h
    (isOriented_joint ho ho ho), agrees_of_isRestriction hf hA (h := A.exists_lift)
      (h' := A.exists_lift) (g' := g) g.gram_lift (fun _ _ _ => rfl) fun _ _ _ => rfl⟩

end InstantonWeb
