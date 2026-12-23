/-
No connection on a marked bundle of the data of `J♯` is reducible.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.Supplements.StrongMarking.Hopf
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UnitField
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Preimage
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Complement

/-!
# Connections on the marked bundles of `J♯`

On the ball at infinity a marked bundle has no parallel section without zeros, because of the arc
which starts on a circle of the Hopf link.  So every connection is irreducible over the ball, also
off the link and the arc, and has no automorphisms.

## Main results

* `FurtherProofs.WebHomology.isIrreducibleOver_markedBall`
* `FurtherProofs.WebHomology.isIrreducibleOver_diff`
* `FurtherProofs.WebHomology.isFree_data`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Metric
open InstantonWeb hiding Space

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.Official

private theorem isOpen_markedBall {K : Web} {r : ℝ} (hr : IsBallRadius K r) :
    IsOpen (markedBall r) := by
  obtain ⟨φ, -, hφ, -, -, h, -⟩ := exists_isHopfBall hr
  rw [h]
  exact φ.symm.isOpen_image_of_subset_source isOpen_ball fun y _ => hφ.ge (mem_univ y)

section

variable {K : Web} {r : ℝ} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)} {P : BifoldBundle A}
  {B : FrameOneForm A} {R : Set ThreeSphere} {L : SpinLift P R} (hr : IsBallRadius K r)
  (hL : L.IsMarking (markedBall r) (hopfArc r))
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (hB : P.IsConnection B)
  {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

include hr hL

/-- **Connections are irreducible** over the ball at infinity. -/
theorem isIrreducibleOver_markedBall (ha : (quaternionBundle g ho hA hB).IsConnection a) :
    (quaternionBundle g ho hA hB).IsIrreducibleOver (markedBall r) a := by
  intro f hf x hx
  by_contra hfx
  obtain ⟨φ, hφ, hφt, -, -, hball, -⟩ := exists_isHopfBall hr
  have hs : ball 0 1 ⊆ φ.symm.source := fun y _ => hφt.ge (mem_univ y)
  have hc : IsPreconnected (markedBall r) := by
    rw [hball]
    exact (convex_ball 0 1).isPreconnected.image _ (φ.symm.continuousOn.mono hs)
  have h1 {y : ThreeSphere} (hy : y ∈ markedBall r) : ‖f x‖ = ‖f y‖ :=
    MetricBundle.norm_eq_of_deriv_eq_zero
      (F := ((quaternionBundle g ho hA hB).recentre ha.1).toMetricBundle) (isOpen_markedBall hr) hc
      (fun z hz => (hf z hz).1.isDiffAt) (fun z hz i => congrArg
        (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
        ((congrFun (QuaternionBundle.gradient_recentre ha.1 f) z).trans (hf z hz).2.2)) hx hy
  obtain ⟨Φ, δ, hΦ, hΦb⟩ := exists_isTorusChart hr
  obtain ⟨c, hc⟩ := exists_isUnitField g ho hA hB (f := f) Φ.open_source fun y hy =>
    ⟨(hf y (hΦb hy)).1, (hf y (hΦb hy)).2.1, fun h0 => hfx (norm_eq_zero.1
      ((h1 (hΦb hy)).trans (norm_eq_zero.2 h0)))⟩
  have : LocallyPathConnectedSpace ThreeSphere :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) ThreeSphere
  refine hΦ.not_isUnitField hΦb hL (fun i y hy hyΦ => exists_isOddRoot (isWeb_sharpSet hr) hy
    ⟨hyΦ.2, fun h => ?_⟩ ?_ ?_ (c := fun z => Φ.symm ((Φ (A.chart i y)).1, z)) ?_ ?_) hc
  · exact disjoint_left.1 hφ.disjoint (image_mono ball_subset_closedBall
      (hball.le (hΦb hyΦ.1))) (image_mono K.vertices_subset h)
  · filter_upwards [Φ.open_source.mem_nhds hyΦ.1] with m hm using (Φ.continuousAt hm).snd
  · filter_upwards [Φ.open_source.mem_nhds hyΦ.1] with m hm using hΦ.mem_iff hm
  · rw [← (hΦ.mem_iff hyΦ.1).1 hyΦ.2]
    exact Φ.left_inv hyΦ.1
  · filter_upwards [ball_mem_nhds 0 hΦ.pos] with z hz
    have h2 : ((Φ (A.chart i y)).1, z) ∈ Φ.target := hΦ.target_eq ▸ ⟨mem_univ _, hz⟩
    exact ⟨ContinuousAt.comp (g := Φ.symm) (Φ.symm.continuousAt h2) (by fun_prop),
      congrArg Prod.snd (Φ.right_inv h2)⟩

/-- **Connections are irreducible** off the Hopf link and the arc. -/
theorem isIrreducibleOver_diff (ha : (quaternionBundle g ho hA hB).IsConnection a) :
    (quaternionBundle g ho hA hB).IsIrreducibleOver (markedBall r \ (sharpSet K r ∪ hopfArc r)) a :=
  (isIrreducibleOver_markedBall hr hL g ho hA hB ha).diff (isOpen_markedBall hr) ha
    (isSlight_preimage A (isSlight_hopfArc r))

end

/-- **Critical connections** of the data of `J♯` have no automorphisms. -/
theorem isFree_data {K : Web} (a : SharpData K) : IsFree a.data := fun _ _ hτ _ _ hx =>
  Supplements.StrongMarking.eq_one_of_hopf a.ball.2 hτ hx

end FurtherProofs.WebHomology
