/-
First properties of nodes of Morse functions on four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex

/-!
# First properties of nodes

A node of a field is regular, and so is a node of a function.  Two cuts, one above the zeros of
index at most one and one above those of index at most two, exclude every orbit from a zero of
index at least three to one of index two; so the condition on connections is that on the pairs of
zeros of index two alone.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.isRegular`, `IsNodeOf.isRegular`.
* `HandleCalculus.Cerf.not_tendsto_of_isFlowCut`: no orbit runs down through a cut.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}
  {f : M → ℝ}

/-- A node of a field is regular: along the field the cut increases on its level. -/
theorem IsFieldNode.isRegular (h : IsFieldNode X φ N) : N.IsRegular :=
  ⟨h.isFlowCut.contMDiff, fun x hx h0 => by
    have h1 : differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut x (X x) = 0 := DFunLike.congr_fun h0 (X x)
    exact (h.isFlowCut.pos x hx).ne' h1, h.isTubeSystem⟩

/-- A node of a function is regular. -/
theorem IsNodeOf.isRegular (h : IsNodeOf f N) : N.IsRegular :=
  let ⟨_, _, _, hN⟩ := h
  hN.isRegular

/-- No orbit goes from a zero above a cut to one below it. -/
theorem not_tendsto_of_isFlowCut {h : M → ℝ} (hh : IsFlowCut X h) (hφ : IsFlowOf φ X)
    {x p q : M} (hp : 0 < h p) (hq : h q < 0)
    (hbot : Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    ¬Tendsto (fun t => φ t x) atTop (𝓝 q) := fun htop => by
  have hA := (hh.contMDiff.continuous.tendsto p).comp hbot
  have hB := (hh.contMDiff.continuous.tendsto q).comp htop
  obtain ⟨s, hs⟩ := (hA.eventually (eventually_gt_nhds hp)).exists
  obtain ⟨t, ht, hst⟩ := ((hB.eventually (eventually_lt_nhds hq)).and
    (eventually_gt_atTop s)).exists
  have ht' : h (φ t x) < 0 := ht
  linarith [hh.pos_of_lt hφ (le_of_lt (show 0 < h (φ s x) from hs)) hst]

end HandleCalculus.Cerf

end
