/-
Exchanging the sheets of a pair along a part of their double sum off the boundary.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.SwapMap

/-!
# The swap map near the boundary

The flows of a transverse pair of maps keep the boundary.  So a part of the double sum off the
boundary has no arc over a crossing point on the boundary and no piece that reaches it, and the
swap changes nothing there: near the boundary the swap map is the second map, flattened off its
level.

## Main results

* `FurtherTheorems.ZeroSurgery.eventually_swapMap_eq`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff
open Circle (phase CrossingFlows PushFlow)
open Canon Manifold3.JunkSwap

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w δ : ℝ} {D : CrossingFlows f g r} {T : Set N} {x : N}

/-- A flow keeps the boundary. -/
theorem isBoundaryPoint_flow (P : PushFlow f g r) (s : ℝ) (hx : (𝓡∂ 3).IsBoundaryPoint x) :
    (𝓡∂ 3).IsBoundaryPoint (P.flow s x) :=
  (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ 3) (𝓡∂ 3)
    (Homeomorph.isOpenEmbedding (X := N) (Y := N)
      { toFun := P.flow s
        invFun := P.flow (-s)
        left_inv := P.flow_neg_apply s
        right_inv := P.flow_apply_neg s
        continuous_toFun := P.continuous_flow_apply s
        continuous_invFun := P.continuous_flow_apply (-s) }) x).2 hx

/-- Along a sheet a part off the boundary has no piece that reaches the boundary. -/
private theorem sideLabel_eq_false (D : CrossingFlows f g r)
    (hT : ∀ y ∈ T, ¬ (𝓡∂ 3).IsBoundaryPoint y) (hx : (𝓡∂ 3).IsBoundaryPoint x) :
    sideLabel D T x = false := by
  classical
  exact decide_eq_false fun h =>
    hT _ h (isBoundaryPoint_flow D.left _ (isBoundaryPoint_flow D.right _ hx))

/-- **Near the boundary the swap along a part off the boundary is the second map**, flattened off
its level. -/
theorem eventually_swapMap_eq (h : IsPart D T w δ) (hT : ∀ y ∈ T, ¬ (𝓡∂ 3).IsBoundaryPoint y)
    (hx : (𝓡∂ 3).IsBoundaryPoint x) :
    ∀ᶠ z in 𝓝 x, swapMap D T w δ z = fstValue g w false z := by
  have hG := h.isGlued_swap
  rcases IsGlued.cases (f := f) (g := g) h.pos h.lt h.abs_shift x with
    hb | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hl : ∀ j, arcLabel D T j (D.foot x) = false := fun j => by
      classical
      exact decide_eq_false fun h => hT _ h (isBoundaryPoint_flow D.left _
        (isBoundaryPoint_flow D.right _ (isBoundaryPoint_flow D.right _
          (isBoundaryPoint_flow D.left _ hx))))
    filter_upwards [IsGlued.eventually_pick_box h hb] with z hz
    rw [swapMap, hz.2.2.2, hl, hl]
    rfl
  · filter_upwards [hG.eventually_pick_fst h hu (h.abs_phase_lt_of_le hv)] with z hz
    rw [swapMap, hz.2, sideLabel_eq_false D hT hx]
  · filter_upwards [hG.eventually_pick_snd h (h.abs_phase_lt_of_le hu) hv] with z hz
    rw [swapMap, hz.2, sideLabel_eq_false D.symm hT hx, fstValue,
      exp_swapExponent_of_snd_off h.pos false false (by linarith [hz.1.2, h.pos])]
    simp [sndValue]
  · filter_upwards [hG.eventually_pick_off h hu hv] with z hz
    rw [swapMap, hz.2, hG.off_fst _ z hz.1.1 hz.1.2]

end FurtherTheorems.ZeroSurgery

end
