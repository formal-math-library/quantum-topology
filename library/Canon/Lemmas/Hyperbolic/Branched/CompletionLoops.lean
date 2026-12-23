/-
The completion of the lifted covering is simply connected.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Contractible
import Canon.Lemmas.Hyperbolic.Branched.AxisBall
import Canon.Lemmas.Hyperbolic.Branched.Deck
import Canon.Lemmas.Topology.DenseSimplyConnected

/-!
# The completion is locally hyperbolically convex and simply connected

Every point of the completion is the centre of a hyperbolically convex ball that meets the
covering space in a connected set, so the completion is simply connected when the covering space
is.

## Main results

* `Hyperbolic.Branched.exists_isHypBall_completion`.
* `Hyperbolic.Branched.simplyConnectedSpace_completion`.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)

noncomputable section

namespace Hyperbolic.Branched

open InfiniteCone LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] [CompleteSpace Y] {Sing : Set Y}
  {y : Y} {C : AxisChart Y Sing y} {π : E → Y} {h : IsLiftCover π}

/-- The points of the covering space in a ball about an axis point are connected. -/
theorem IsAxisBall.isPathConnected_inter_range {x : Completion (LiftedSpace h)}
    {Φ : InfiniteCone → Completion (LiftedSpace h)} {s : InfiniteCone → E}
    (hb : IsAxisBall C x Φ s) (hrange : range π = Singᶜ) :
    IsPathConnected
      (ball x (C.radius / 8) ∩ range ((↑) : LiftedSpace h → Completion (LiftedSpace h))) := by
  have hρ : 0 < C.radius / 8 := by linarith [C.radius_pos]
  have hbox : IsPathConnected (punctured (C.radius / 8)) := by
    convert ((convex_polarBox (C.radius / 8)).isPathConnected (polarBox_nonempty hρ)).image
      continuous_ofTriple
    exact Subset.antisymm (fun p hp => ⟨triple p, triple_mem_polarBox hρ hp, ofTriple_triple p⟩)
      (image_subset_iff.2 fun v hv => (ofTriple_mem_punctured hρ hv).1)
  convert hbox.image' (f := Φ) ((LipschitzOnWith.of_dist_le_mul (K := 1) fun p hp q hq => by
    rw [hb.dist_eq p hp.1 q hq.1, NNReal.coe_one, one_mul]).continuousOn) using 1
  ext z
  refine ⟨fun ⟨hz, hzr⟩ => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hb.image_eq.symm.subset hz
    exact ⟨p, ⟨hp, (hb.mem_range_coe_iff hrange hp).1 hzr⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hb.image_eq.subset (mem_image_of_mem Φ hp.1),
      (hb.mem_range_coe_iff hrange hp.1).2 hp.2⟩

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- Every point of the completion has a hyperbolically convex ball that meets the covering space in
a connected set. -/
theorem exists_isHypBall_completion (hrange : range π = Singᶜ)
    (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π)
    (x : Completion (LiftedSpace h)) :
    ∃ r, HypConvex.IsHypBall x r ∧
      IsPathConnected (ball x r ∩ range ((↑) : LiftedSpace h → Completion (LiftedSpace h))) := by
  by_cases hx : proj x ∈ Sing
  · obtain ⟨C, hC⟩ := hS _ hx
    obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := x) rfl
    exact ⟨_, hb.isHypBall, hb.isPathConnected_inter_range hrange⟩
  · obtain ⟨dev, hdev⟩ := exists_dev h
    have hD := isDeveloping_extension (h := h) hdev
    obtain ⟨ε, hε, hsub, hiso, himg⟩ := hD.chart x (notMem_compl_iff.2 <| by
      rw [range_coe, mem_preimage, hrange]; exact hx)
    have : Nonempty (Completion (LiftedSpace h)) := ⟨x⟩
    choose! g hg hgu using fun u (hu : u ∈ ball (extend dev x) ε) => himg.symm.subset hu
    have hgd : ∀ a ∈ ball (extend dev x) ε, ∀ b ∈ ball (extend dev x) ε,
        dist (g a) (g b) = dist a b := fun a ha b hb => by
      rw [← hiso _ (hg a ha) _ (hg b hb), hgu a ha, hgu b hb]
    have hgx : g (extend dev x) = x := dist_eq_zero.1 <| by
      rw [← hiso _ (hg _ (mem_ball_self hε)) x (mem_ball_self hε), hgu _ (mem_ball_self hε),
        dist_self]
    have hball : HypConvex.IsHypBall x ε := by
      have himg' : g '' ball (extend dev x) ε = ball (g (extend dev x)) ε := by
        rw [hgx]
        refine Subset.antisymm (image_subset_iff.2 hg) fun p hp => ?_
        have hp' : extend dev p ∈ ball (extend dev x) ε := himg.subset (mem_image_of_mem _ hp)
        refine ⟨_, hp', dist_eq_zero.1 ?_⟩
        rw [← hiso _ (hg _ hp') p hp, hgu _ hp', dist_self]
      exact hgx ▸ (UpperHalfSpace.isHypBall (extend dev x) hε).of_image_ball hgd himg'
    refine ⟨ε, hball, ?_⟩
    rw [inter_eq_left.2 fun p hp => notMem_compl_iff.1 (hsub hp)]
    exact hball.isSimplyConnected.isPathConnected

/-- **The completion is simply connected.** -/
theorem simplyConnectedSpace_completion (hrange : range π = Singᶜ)
    (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π) :
    SimplyConnectedSpace (Completion (LiftedSpace h)) := by
  have hloc := exists_isHypBall_completion (h := h) hrange hS
  have := HypConvex.locallyPathConnectedSpace fun x => (hloc x).imp fun _ hr => hr.1
  have : SimplyConnectedSpace (LiftedSpace h) := ‹SimplyConnectedSpace E›
  refine Topology.simplyConnectedSpace_of_dense Completion.denseRange_coe ?_ fun x => ?_
  · rw [← image_univ]
    refine (Completion.coe_isometry.isEmbedding.isSimplyConnected_image).2 ?_
    exact (Homeomorph.Set.univ (LiftedSpace h)).toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨r, hr, hpc⟩ := hloc x
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr.pos, hr.isSimplyConnected, hpc⟩

end Hyperbolic.Branched
