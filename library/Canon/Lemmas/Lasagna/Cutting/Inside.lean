/-
A diagram which a ball carries into a surface.
-/
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.Cutting.ImageFrames
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls

/-!
# A diagram inside a ball

If a ball carries the points of a diagram onto the part of a surface in it and the positive bases
and the field to ones of the surface, then the surface crosses the sphere of the ball along the
output link, and it is the union of the image of the diagram and of its part off the open ball.

## Main results

* `Lasagna.Diagram.crosses_of_image`: the crossing.
* `Lasagna.Diagram.isUnionAlong_of_image`: the union.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {ι : Type} [Finite ι]
  {L₁ : ι → SphereLink} {K : SphereLink} {S S₂ : Surface I W}

/-- **The crossing.**  A surface that contains the image of a diagram under a ball, as its part
in the ball, crosses the sphere of the ball along the output link. -/
theorem Diagram.crosses_of_image (D₁ : Diagram L₁ K) (b : Ball o)
    (hc : b.toFun '' D₁.surface.carrier = S.carrier ∩ b.image)
    (hf : Prod.map (tangentMap (𝓡 4) I b.toFun) (tangentMap (𝓡 4) I b.toFun) ''
      D₁.surface.frames ⊆ S.frames)
    (hn : tangentMap (𝓡 4) I b.toFun '' D₁.surface.normal ⊆ S.normal) : S.Crosses b K := by
  obtain ⟨U, hU, hcU, hs, hinj, -⟩ := b.exists_open'
  refine D₁.crosses_standard'.comp hU hs ?_ (b := b) rfl (fun p => ?_)
    (fun Q hQ _ => hf (mem_image_of_mem _ hQ)) fun v hv _ => hn (mem_image_of_mem _ hv)
  · exact (image_id _).trans_subset hcU
  · constructor
    · intro h
      obtain ⟨x, hx, e⟩ := hc.ge ⟨h, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
      rwa [hinj (hcU (D₁.carrier_subset' hx)) (hcU (sphere_subset_closedBall p.2)) e] at hx
    · exact fun h => (hc.le (mem_image_of_mem _ h)).1

/-- **The union.**  A surface is the union along the ball of its part off the open ball and of a
diagram carried into it. -/
theorem Diagram.isUnionAlong_of_image (D₁ : Diagram L₁ K) (b : Ball o)
    (hc : b.toFun '' D₁.surface.carrier = S.carrier ∩ b.image)
    (hf : Prod.map (tangentMap (𝓡 4) I b.toFun) (tangentMap (𝓡 4) I b.toFun) ''
      D₁.surface.frames ⊆ S.frames)
    (hn : tangentMap (𝓡 4) I b.toFun '' D₁.surface.normal ⊆ S.normal)
    (hc₂ : S₂.carrier = S.carrier \ b.toFun '' Metric.ball 0 1)
    (hf₂ : S₂.frames = {q | q ∈ S.frames ∧ q.1.proj ∉ b.toFun '' Metric.ball 0 1})
    (hn₂ : S₂.normal = {v | v ∈ S.normal ∧ v.proj ∉ b.toFun '' Metric.ball 0 1}) :
    Surface.IsUnionAlong b S₂ D₁.surface S := by
  refine Surface.isUnionAlong_of_cut b hc₂ hf₂ hn₂ hc (Subset.antisymm ?_ fun q hq =>
    Surface.mem_frames_image _ _ hf hq.1
      (hc.ge ⟨(S.proj_mem_carrier_of_mem_frames hq.1).1, hq.2⟩))
    (Subset.antisymm ?_ fun v hv => Surface.mem_normal_image _ _ hn hv.1
      (hc.ge ⟨S.proj_mem_carrier_of_mem_normal hv.1, hv.2⟩))
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hf (mem_image_of_mem _ hp), mem_image_of_mem _
      (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_frames hp).1)⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hn (mem_image_of_mem _ hp), mem_image_of_mem _
      (D₁.carrier_subset' (D₁.surface.proj_mem_carrier_of_mem_normal hp))⟩

end Lasagna

end
