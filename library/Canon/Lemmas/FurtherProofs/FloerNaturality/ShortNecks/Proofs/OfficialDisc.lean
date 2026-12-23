/-
The disc of a stabilisation as a place for necks.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NecksOver

/-!
# The disc of a stabilisation

The chart of a stabilisation datum, multiplied by four, is a coordinate with values in the disc of
radius four.  Its disc misses the circles and the basepoint, and the data of the diagram are
standard over it.

## Main results

* `FurtherProofs.FloerNaturality.exists_coordinates_chart`: the coordinate.
* `FurtherProofs.FloerNaturality.exists_place_chart`: the place for necks.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  (K : StabilisationDatum D J)

/-- **The chart of a stabilisation**, multiplied by four, as a coordinate. -/
theorem exists_coordinates_chart : ∃ c : BoundaryCoordinates D.Surface 1,
    (c.coord 0).target = ball 0 4 ∧ (c.coord 0).source = K.chart.symm '' ball 0 1 ∧
      ∀ x, c.coord 0 x = 4 * K.chart x := by
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have ht : (scaledChart K.chart 0 h4).target = ball 0 4 := scaledChart_target _ _ _
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans
      K.closedBall_subset)
  have hs : ∀ x, x ∈ (scaledChart K.chart 0 h4).source ↔ x ∈ K.chart.source ∧ ‖K.chart x‖ < 1 := by
    intro x
    rw [mem_scaledChart_source, sub_zero, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have h0 : (0 : ℂ) ∈ K.chart.target := K.closedBall_subset (mem_closedBall_self zero_le_one)
  refine ⟨{ point := fun _ => K.chart.symm 0
            coord := fun _ => scaledChart K.chart 0 h4
            coord_mem := fun _ => scaledChart_mem_maximalAtlas K.chart_mem 0 h4
            point_mem := fun _ => (hs _).2 ⟨K.chart.map_target h0, by simp [K.chart.right_inv h0]⟩
            coord_point := fun _ => by
              rw [scaledChart_apply, K.chart.right_inv h0, sub_zero, mul_zero]
            closedBall_subset := fun _ => ht ▸ closedBall_subset_ball (by norm_num)
            pairwise_disjoint := fun a b h => absurd (Subsingleton.elim a b) h }, ht,
    Set.ext fun x => (hs x).trans ⟨fun h => ⟨_, mem_ball_zero_iff.2 h.2, K.chart.left_inv h.1⟩, ?_⟩,
    fun x => (scaledChart_apply _ _ _ _).trans (by rw [sub_zero])⟩
  rintro ⟨v, hv, rfl⟩
  have hvt := K.closedBall_subset (ball_subset_closedBall hv)
  exact ⟨K.chart.map_target hvt, by rw [K.chart.right_inv hvt]; exact mem_ball_zero_iff.1 hv⟩

/-- **The disc of a stabilisation** is a place for necks, with standard data. -/
theorem exists_place_chart (hd : 0 < D.genus + 1 - 1) :
    ∃ N : NeckPlace (AnalyticBridge.pointed D hd),
      (N.coord.coord 0).source = K.chart.symm '' ball 0 1 ∧
      (∀ x, N.coord.coord 0 x = 4 * K.chart x) ∧ N.IsQuiet (AnalyticBridge.data D hd) := by
  obtain ⟨c, ht, hs, hc⟩ := exists_coordinates_chart K
  have hsub : (c.coord 0).source ⊆ K.chart.symm '' closedBall 0 1 :=
    hs.trans_subset (image_mono ball_subset_closedBall)
  refine ⟨⟨c, ht, K.disjoint_disc.mono hsub (union_subset_union_right _ ?_)⟩, hs, hc, ?_⟩
  · rintro _ ⟨-, rfl⟩
    rfl
  · rintro x ⟨a, ha, ha'⟩
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact K.mem_nearDiagonal p ⟨k, hsub ha'⟩

end FurtherProofs.FloerNaturality

end
