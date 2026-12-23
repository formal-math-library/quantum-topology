/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Tracks
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# The exterior of a graph under a fitted isomorphism

An isomorphism of `G`-graphs is isotopic to a homeomorphism that carries boxes to boxes.  This
homeomorphism carries the exterior of the one graph to that of the other and keeps the orientation.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.Fitting.image_body`, `image_exterior`: the body and the
  exterior.
* `FurtherTheorems.GraphHQFT.Thickening.Fitting.isLocalCycleAt_move`: the orientation.
-/

open Set AlgebraicTopology
open scoped Manifold unitInterval

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening.Fitting

open FurtherTheory.GraphHQFT (RibbonGraph GGraph)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {f : P.Iso Q} (F : Fitting f)

/-- The boundary of the manifold goes to the boundary all the time. -/
theorem move_mem_boundary_iff (u : I) {w : P.space.W} :
    F.move u w ∈ (𝓡∂ (2 + 1)).boundary Q.space.W ↔ w ∈ (𝓡∂ (2 + 1)).boundary P.space.W := by
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2 + 1)
    (F.isHomeomorph_move u).isOpenEmbedding w
  rwa [TopManifold.boundary_eq_modelBoundary, TopManifold.boundary_eq_modelBoundary] at h

/-- **The body goes to the body.** -/
theorem image_body : F.move 1 '' P.graph.body = Q.graph.body := by
  rw [RibbonGraph.body, RibbonGraph.body, image_iUnion,
    ← (Equiv.sumCongr f.arc f.coupon).surjective.iUnion_comp]
  refine iUnion_congr fun e => ?_
  rw [image_image]
  exact image_congr (F.move_one e)

/-- **The exterior goes to the exterior.** -/
theorem image_exterior : F.move 1 '' P.graph.exterior = Q.graph.exterior := by
  let e := (F.isHomeomorph_move 1).homeomorph
  change e '' (interior P.graph.body)ᶜ = _
  rw [e.image_compl, e.image_interior]
  exact congrArg (fun A => (interior A)ᶜ) F.image_body

/-- **The orientation is kept** all the time. -/
theorem isLocalCycleAt_move (u : I) {w : P.space.W} (hw : w ∉ (𝓡∂ (2 + 1)).boundary P.space.W)
    {c : singularChain P.space.W 3}
    (hc : Manifold.IsLocalCycleAt P.space.orientation.toOrientation c w) :
    Manifold.IsLocalCycleAt Q.space.orientation.toOrientation
      (singularChainPush 3 ⟨F.move u, (F.isHomeomorph_move u).continuous⟩ c) (F.move u w) := by
  let J : I → Q.space.W ≃ₜ Q.space.W := fun u =>
    f.toDiffeomorph.toHomeomorph.symm.trans (F.isHomeomorph_move u).homeomorph
  have hJ : ∀ u w, J u (f.toDiffeomorph w) = F.move u w := fun u w =>
    congrArg (F.move u) (f.toDiffeomorph.toHomeomorph.symm_apply_apply w)
  have hint : ∀ {w : Q.space.W}, (𝓡∂ (2 + 1)).IsInteriorPoint w ↔
      w ∉ (𝓡∂ (2 + 1)).boundary Q.space.W := fun {w} =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w)
  have hm : ∀ u, (𝓡∂ (2 + 1)).IsInteriorPoint (F.move u w) := fun u =>
    hint.2 fun h => hw ((F.move_mem_boundary_iff u).1 h)
  have h₀ := hc.push (by simp) ⟨_, f.toDiffeomorph.continuous⟩
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).2 hw) (F.move_zero w ▸ hm 0)
    (f.toDiffeomorph.mdifferentiable (by simp) w)
    ((P.space.orientation.preservesAt_toOrientation_iff Q.space.orientation w).2 (f.isPreserving w))
    fun _ h => f.toDiffeomorph.injective h
  have h₁ := h₀.push_homeomorphPreserves (by simp) (J u) (Surface.homeomorphPreserves_of_isotopy
    (F := J) (F.continuous_move.comp (continuous_fst.prodMk
      (f.toDiffeomorph.symm.continuous.comp continuous_snd))) (Homeomorph.ext fun w => ?_)
    (fun s y hy => hint.2 fun h => ?_) u) (F.move_zero w ▸ hm 0) (hJ u w ▸ hm u)
  · rw [← singularChainPush_comp] at h₁
    exact (congrArg₂ (Manifold.IsLocalCycleAt Q.space.orientation.toOrientation)
      (congrArg (fun g => singularChainPush 3 g c) (ContinuousMap.ext (hJ u))) (hJ u w)).mp h₁
  · exact (F.move_zero _).trans (f.toDiffeomorph.toHomeomorph.apply_symm_apply w)
  · obtain ⟨y, rfl⟩ : ∃ z, f.toDiffeomorph z = y := f.toDiffeomorph.surjective y
    rw [hJ, F.move_mem_boundary_iff s, ← F.move_mem_boundary_iff 0, F.move_zero] at h
    exact hint.1 hy h

/-- The orientation is kept on a part of the manifold. -/
theorem isLocalCycleAt_restrict (u : I) {A : Set P.space.W} {q : A}
    (hq : (q : P.space.W) ∉ (𝓡∂ (2 + 1)).boundary P.space.W) {c : singularChain A 3}
    (hc : Manifold.IsLocalCycleAt P.space.orientation.toOrientation
      (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q) :
    Manifold.IsLocalCycleAt Q.space.orientation.toOrientation (singularChainPush 3
      ⟨A.domRestrict (F.move u), (F.isHomeomorph_move u).continuous.continuousOn.domRestrict⟩ c)
        (F.move u q) := by
  have := F.isLocalCycleAt_move u hq hc
  rwa [← singularChainPush_comp] at this

end FurtherTheorems.GraphHQFT.Thickening.Fitting

end
