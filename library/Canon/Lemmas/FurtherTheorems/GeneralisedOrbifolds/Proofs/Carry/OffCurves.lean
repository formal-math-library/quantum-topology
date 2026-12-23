/-
A graph in a bordism is moved off a set covered by countably many `C¹` curves.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.SpaceAvoid

/-!
# A graph moved off curves in a bordism

Read in the chart of a graph, a closed set without marked points meets the drawing in a compact
part of the open cube.  When the set is covered by countably many curves of class `C¹`, general
position in space gives an equivalence of the bordism with itself that carries the graph off it.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_bordismEquiv_disjoint`.
-/

open BordismB CategoryTheory DGGPR Filter Function MonoidalCategory RibbonGraphB Set
open RibbonGraphB.Diagram
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- Where a drawing reaches a closed set without marked points it stays away from the faces. -/
theorem isCompact_inter_preimage_chart (G : CobordismGraph (S := S) (S' := S') W)
    (h : G.nhd.Nonempty) {Γ : Set W.carrier} (hΓ : IsClosed Γ)
    (hin : ∀ p ∈ S.marks, W.inEnd p.pt ∉ Γ) (hout : ∀ p ∈ S'.marks, W.outEnd p.pt ∉ Γ) :
    IsCompact (G.diagram.support ∩ openCube ∩ G.chart h ⁻¹' Γ) := by
  refine G.diagram.isCompact_support.of_isClosed_subset
    (isClosed_iff_ultrafilter.2 fun q l hl hlE => ?_) fun p hp => hp.1.1
  have hqs : q ∈ G.diagram.support := G.diagram.isCompact_support.isClosed.mem_of_tendsto
    (f := id) hl (mem_of_superset hlE fun p hp => hp.1.1)
  obtain ⟨x, hxΓ, hx⟩ := hΓ.isCompact.ultrafilter_le_nhds' (l.map (G.chart h))
    (Ultrafilter.mem_map.2 (mem_of_superset hlE fun p hp => hp.2))
  rcases mem_openCube_or_face G.diagram hqs with hc | ⟨top, a, ha, rfl⟩
  · refine ⟨⟨hqs, hc⟩, ?_⟩
    rwa [mem_preimage, ← tendsto_nhds_unique (show Tendsto (G.chart h) l (𝓝 x) from hx)
      ((G.mdifferentiableAt_chart h (G.support_subset_nhd ⟨hqs, hc⟩)).continuousAt.tendsto.mono_left
        hl)]
  · have hlD : (l : Filter (ℝ × ℝ × ℝ)) ≤ 𝓟 (G.diagram.support ∩ openCube) :=
      le_principal_iff.2 (mem_of_superset hlE inter_subset_left)
    cases top
    · obtain ⟨p, hp, _, hend⟩ := G.bottom_end a ha
      have e : x = W.inEnd p.pt := hend.eq_of_tendsto
        W.isLocalDiffeomorph_inCollar.contMDiff.continuous W.injective_inCollar G.diagram ha hl hlD
        hx
      exact absurd (e ▸ hxΓ) (hin p hp)
    · obtain ⟨p, hp, _, hend⟩ := G.top_end a ha
      have e : x = W.outEnd p.pt := hend.eq_of_tendsto
        W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar G.diagram ha hl
        hlD hx
      exact absurd (e ▸ hxΓ) (hout p hp)

/-- **A graph is moved off curves.**  When a closed set without marked points is covered by
countably many curves of class `C¹`, an equivalence of the bordism with itself carries the graph
off it. -/
theorem exists_bordismEquiv_disjoint (G : CobordismGraph (S := S) (S' := S') W)
    {Γ : Set W.carrier} (hΓ : IsClosed Γ) (hin : ∀ p ∈ S.marks, W.inEnd p.pt ∉ Γ)
    (hout : ∀ p ∈ S'.marks, W.outEnd p.pt ∉ Γ) {ι : Type*} [Countable ι] {c : ι → ℝ → W.carrier}
    {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) 1 (c i) (D i)) (hΓc : Γ ⊆ ⋃ i, c i '' D i) :
    ∃ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
      (_ : CGP.IsBordismEquiv W W ψ), Disjoint (ψ '' G.support) Γ := by
  by_cases hne : G.nhd.Nonempty
  swap
  · refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, disjoint_left.2 ?_⟩
    rintro _ ⟨y, (hy | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    exacts [absurd (mem_iUnion.1 hy).choose hne, hin p hp, hout p hp]
  set φ := G.chart hne
  set N := G.nhd ∩ openCube with hN
  have hNo : IsOpen N := G.isOpen_nhd.inter isOpen_openCube
  have hld : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ z := fun z hz =>
    (isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart hne) (G.preservesAt_chart hne)
      hz.1).1
  have hinjN : InjOn φ N := (G.injOn_chart hne).mono inter_subset_left
  set E := G.diagram.support ∩ openCube ∩ φ ⁻¹' Γ
  have hE : IsCompact E := isCompact_inter_preimage_chart G hne hΓ hin hout
  have hP : ∀ b, ∀ q ∈ unitSquare, G.diagram.plaque b q ∈ N := fun b q hq =>
    ⟨G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨b, q, hq, rfl⟩),
      G.diagram.plaque_mem_openCube b q hq⟩, G.diagram.plaque_mem_openCube b q hq⟩
  obtain ⟨K₀, hK₀, hEK₀, hK₀N⟩ := exists_compact_between
    (hE.union (isCompact_iUnion fun b =>
      (isCompact_Icc.prod isCompact_Icc).image (G.diagram.plaque_contDiff b).continuous))
    hNo (union_subset (fun p hp => ⟨G.support_subset_nhd hp.1, hp.1.2⟩)
      (iUnion_subset fun b => image_subset_iff.2 fun q hq => hP b q hq))
  obtain ⟨K₁, hK₁, hK₀₁, hK₁N⟩ := exists_compact_between hK₀ hNo hK₀N
  have hcφ : ContinuousOn φ N := fun z hz => (hld z hz).contMDiffAt.continuousAt.continuousWithinAt
  have : Nonempty (ℝ × ℝ × ℝ) := ⟨0⟩
  obtain ⟨g, hg, hstrand, hplaque⟩ := exists_supported_avoid G.diagram.strand_contDiff
    G.diagram.plaque_contDiff G.diagram.plaque_immersion
    (fun b b' q hq q' hq' e => G.diagram.plaque_injective b b' q q' hq hq' e)
    (isOpen_interior (s := K₁)) hK₀ hK₀₁
    (fun b q hq => hEK₀ (Or.inr (mem_iUnion.2 ⟨b, q, hq, rfl⟩)))
    ((hcφ.mono hK₁N).preimage_isClosed_of_isClosed hK₁.isClosed hΓ)
    (c := fun i => invFunOn φ N ∘ c i) (D := fun i => D i ∩ c i ⁻¹' (φ '' N))
    (fun i => (hc i).continuousOn.isOpen_inter_preimage (hD i)
      (Manifold.isOpen_image_of_isLocalDiffeomorphAt hNo hld))
    (fun i => contMDiffOn_iff_contDiffOn.1 fun s hs => by
      obtain ⟨z, hz, hzs⟩ := hs.2
      refine (ContMDiffAt.comp s ?_ ((hc i).contMDiffAt ((hD i).mem_nhds hs.1))).contMDiffWithinAt
      rw [← hzs]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn hNo hinjN hz
        (hld z hz)).contMDiffAt.of_le (by simp))
    (fun x hx => by
      obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 (hΓc hx.1.2)
      have hxN : x ∈ N := hK₁N hx.1.1
      refine mem_iUnion.2 ⟨i, s, ⟨hs, x, hxN, he.symm⟩, ?_⟩
      show invFunOn φ N (c i s) = x
      rw [he]
      exact hinjN.leftInvOn_invFunOn hxN)
    fun r s hs hm => hEK₀ (Or.inl ⟨⟨Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩), (hK₁N hm.1).2⟩, hm.2⟩)
  obtain ⟨K, hK, hKK₁, hfix⟩ := hg.2
  obtain ⟨ψ, hψ, happ, -, -⟩ := exists_chartDiffeo G.isOpen_nhd (G.contMDiffOn_chart hne)
    (G.injOn_chart hne) (G.preservesAt_chart hne) g hg.1 hK
    (hKK₁.trans (interior_subset.trans (hK₁N.trans inter_subset_left))) hfix
  refine ⟨ψ, hψ, disjoint_left.2 ?_⟩
  rintro _ ⟨y, (hy | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩ hyΓ
  · obtain ⟨h', q, ⟨hq, hqc⟩, rfl⟩ := mem_iUnion.1 hy
    rw [happ q (G.support_subset_nhd ⟨hq, hqc⟩)] at hyΓ
    have hgK : g q ∈ K₁ := by
      by_contra hn
      have hq' : q ∉ interior K₁ := fun h => hn (interior_subset (hg.apply_mem_iff.2 h))
      rw [hg.apply_eq hq'] at hyΓ
      exact hq' (hK₀₁ (interior_subset (hEK₀ (Or.inl ⟨⟨hq, hqc⟩, hyΓ⟩))))
    rcases hq with hq | hq
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact hstrand r s hs ⟨hgK, hyΓ⟩
    · obtain ⟨b, q', hq', rfl⟩ := mem_iUnion.1 hq
      exact hplaque b q' hq' ⟨hgK, hyΓ⟩
  · exact hin p hp (hψ.apply_inEnd p.pt ▸ hyΓ)
  · exact hout p hp (hψ.apply_outEnd p.pt ▸ hyΓ)

end FurtherTheorems.GeneralisedOrbifolds

end
