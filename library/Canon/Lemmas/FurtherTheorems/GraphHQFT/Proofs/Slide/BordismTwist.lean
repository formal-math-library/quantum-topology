/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.CollarAttach
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.CollarTwist
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# An isotopy of the ends of a bordism extended to the bordism

The isotopy is extended along the collars of the ends.  The end of the motion carries fundamental
cycles to fundamental cycles.

## Main definitions

* `FurtherTheorems.GraphHQFT.bordismTwist`: the motion.

## Main results

* `FurtherTheorems.GraphHQFT.isFundamentalCycle_bordismTwist`: fundamental cycles.
-/

open Set Function Topology Manifold AlgebraicTopology FieldTheoryResults.RimSystem Module
open FieldTheoryResults.Orbifold (endsMap)
open DefectTQFT (elimCollar)
open scoped unitInterval ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {P Q : BordismB.ClosedOrientedManifold 2} (V : BordismB P Q)
  (h : C(I × (P.carrier ⊕ Q.carrier), P.carrier ⊕ Q.carrier)) (h0 : ∀ p, h (0, p) = p)

/-- **An isotopy of the ends extended to the bordism.** -/
def bordismTwist : C(I × V.carrier, V.carrier) :=
  twist (isOpenEmbedding_elimCollar V) h h0

theorem endsMap_eq (p : P.carrier ⊕ Q.carrier) :
    endsMap V p = elimCollar V.inCollar V.outCollar (halfLineMk 0, p) := by
  rcases p with p | p <;> rfl

/-- On the ends it is the isotopy. -/
theorem bordismTwist_endsMap (l : I) (p : P.carrier ⊕ Q.carrier) :
    bordismTwist V h h0 (l, endsMap V p) = endsMap V (h (l, p)) := by
  rw [endsMap_eq, endsMap_eq]
  exact twist_bottom _ h h0 l p

theorem bordismTwist_zero (w : V.carrier) : bordismTwist V h h0 (0, w) = w :=
  twist_eq_self _ h h0 (.inl rfl)

theorem bijective_bordismTwist (hb : ∀ t, Bijective fun p => h (t, p)) (l : I) :
    Bijective fun w => bordismTwist V h h0 (l, w) :=
  bijective_twist _ h h0 hb l

/-- The boundary is kept. -/
theorem bordismTwist_mem_boundary (l : I) {w : V.carrier}
    (hw : w ∈ (𝓡∂ (2 + 1)).boundary V.carrier) :
    bordismTwist V h h0 (l, w) ∈ (𝓡∂ (2 + 1)).boundary V.carrier := by
  rw [← FieldTheoryResults.Orbifold.range_endsMap] at hw ⊢
  obtain ⟨p, rfl⟩ := hw
  exact ⟨_, (bordismTwist_endsMap V h h0 l p).symm⟩

/-- Near a point that is not in the collar up to height one nothing moves. -/
theorem bordismTwist_eventuallyEq (l : I) {w : V.carrier}
    (hw : w ∉ elimCollar V.inCollar V.outCollar '' {p | halfLineCoord p.1 ≤ 1}) :
    (fun w => bordismTwist V h h0 (l, w)) =ᶠ[𝓝 w] id :=
  Filter.mem_of_superset ((FieldTheoryResults.CollarShrink.isClosed_image_le_one
    (isOpenEmbedding_elimCollar V)).isOpen_compl.mem_nhds hw) fun w' hw' =>
      twist_eq_self (w := w') _ h h0 (.inr fun ⟨p, hp, e⟩ =>
        hw' ⟨p, show halfLineCoord p.1 ≤ 1 from le_of_lt hp, e⟩)

/-- Every inner point is joined in the interior to a point near which nothing moves. -/
theorem exists_mem_component {w : V.carrier} (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    ∃ w' ∈ connectedComponentIn ((𝓡∂ (2 + 1)).interior V.carrier) w,
      w' ∉ elimCollar V.inCollar V.outCollar '' {p | halfLineCoord p.1 ≤ 1} := by
  by_cases hr : w ∈ elimCollar V.inCollar V.outCollar '' {p | halfLineCoord p.1 ≤ 1}
  · obtain ⟨⟨r, p⟩, -, rfl⟩ := hr
    let f : ℝ → V.carrier := fun s => elimCollar V.inCollar V.outCollar (halfLineMk s, p)
    have hf : Continuous f := (isOpenEmbedding_elimCollar V).continuous.comp
      (continuous_halfLineMk.prodMk continuous_const)
    have hsub : f '' Ioi 0 ⊆ (𝓡∂ (2 + 1)).interior V.carrier := by
      rintro _ ⟨s, hs, rfl⟩
      rw [← ModelWithCorners.compl_boundary]
      intro h
      have := (elimCollar_mem_boundary_iff V _).1 h
      rw [halfLineCoord_mk_of_nonneg (le_of_lt hs)] at this
      exact (ne_of_gt hs) this
    have hr : f (halfLineCoord r) = elimCollar V.inCollar V.outCollar (r, p) := by
      simp only [f, halfLineMk_coord]
    have hr0 : halfLineCoord r ∈ Ioi (0 : ℝ) := by
      refine lt_of_le_of_ne (halfLineCoord_nonneg r) fun h => ?_
      exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hw
        ((elimCollar_mem_boundary_iff V _).2 h.symm)
    refine ⟨f 2, (isPreconnected_Ioi.image f hf.continuousOn).subset_connectedComponentIn
      (hr ▸ mem_image_of_mem f hr0) hsub (mem_image_of_mem f (by norm_num)), ?_⟩
    rintro ⟨q, hq, e⟩
    rw [(isOpenEmbedding_elimCollar V).injective e] at hq
    have hq : halfLineCoord (halfLineMk 2) ≤ 1 := hq
    rw [halfLineCoord_mk_of_nonneg (by norm_num)] at hq
    norm_num at hq
  · exact ⟨w, mem_connectedComponentIn hw, hr⟩

/-- **The end of the motion carries fundamental cycles to fundamental cycles.** -/
theorem isFundamentalCycle_bordismTwist (hb : ∀ t, Bijective fun p => h (t, p)) (l : I)
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) V.carrier} {c : singularChain V.carrier 3}
    (hc : IsFundamentalCycle o c) :
    IsFundamentalCycle o (singularChainPush 3
      ((bordismTwist V h h0).comp ((ContinuousMap.const _ l).prodMk (ContinuousMap.id _))) c) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 3 := finrank_euclideanSpace_fin
  set K : C(V.carrier, V.carrier) :=
    (bordismTwist V h h0).comp ((ContinuousMap.const _ l).prodMk (ContinuousMap.id _))
  have hK : Injective K := (bijective_bordismTwist V h h0 hb l).1
  have hbd : singularChainBoundary V.carrier 3 (singularChainPush 3 K c) ∈
      singularChainsIn V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) (3 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ K
      (fun w hw => bordismTwist_mem_boundary V h h0 l hw) hc.2.1
  refine isFundamentalCycle_iff.2 ⟨hn, hbd, fun w hw => ?_⟩
  obtain ⟨w', hw', hout⟩ := exists_mem_component V hw
  have hi : ∀ x ∈ connectedComponentIn ((𝓡∂ (2 + 1)).interior V.carrier) w,
      x ∈ (𝓡∂ (2 + 1)).interior V.carrier := fun x hx => connectedComponentIn_subset _ _ hx
  have hid := bordismTwist_eventuallyEq V h h0 l hout
  have e : K w' = w' := hid.eq_of_nhds
  have hcw : IsLocalCycleAt o c w' := hc.2.2 w' (hi w' hw')
  have hp := hcw.push hn K (hi w' hw') (e.symm ▸ hi w' hw')
    (mdifferentiableAt_id.congr_of_eventuallyEq hid) (o.preservesAt_of_eventuallyEq_id hid)
    fun y hy => hK hy
  rw [e] at hp
  have : LocallyConnectedSpace V.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.carrier
  refine hp.of_isPreconnected hn ?_ isPreconnected_connectedComponentIn hi
    (singularChainsIn_mono (fun x hx hx' => ?_) _ hbd) hw' (mem_connectedComponentIn hw)
  · exact ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).connectedComponentIn
  · exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := V.carrier)) (hi x hx') hx

end FurtherTheorems.GraphHQFT

end
