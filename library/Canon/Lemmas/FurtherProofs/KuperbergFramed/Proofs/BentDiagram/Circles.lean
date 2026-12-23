/-
The attaching circles of a bend.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendDiscs
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendIdentification
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentDiagram.Off

/-!
# The attaching circles of a bend

The bend of a Heegaard surface in a chart off the lower circles has these circles and the oval of
the bend as lower circles. The disc of an old circle is pushed into the bent side, and the surface
without the old circles is the old one with a handle, which the oval cuts.

## Main results

* `FurtherProofs.KuperbergFramed.isAttachingCircles_bend`.
-/

open Set Metric Function Topology Canon.BirthModel FloerAnalysis.Grid
open FloerAnalysis.BendLevel (ovals ovals_eq ovalLoop ovalLoop_spec ovalLoop_neg_one inter_ovalLoop
  injective_ovalLoop)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {U V : Set M}
  {φ : OpenPartialHomeomorph M Space} {g : ℕ} {α : Fin g → Circle → M} {c : Circle → M}

/-- A disc in the closure of a side, with boundary off the chart of a bend, is pushed into the
closure of the bend. -/
theorem exists_pushed_disc (hB : IsBendIn U V φ) (o : Manifold.Orientation (𝓡 3) M)
    (hc : Disjoint φ.source (range c)) {F : closedBall (0 : ℂ) 1 → M} (hF : Continuous F)
    (hFU : range F ⊆ closure U)
    (hFc : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = c u) :
    ∃ G : closedBall (0 : ℂ) 1 → M, Continuous G ∧ range G ⊆ closure V ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → G z = c u := by
  let N : Canon.ClosedOrientedManifold 3 := ⟨M, o.toOther⟩
  obtain ⟨G, hG, hGc⟩ := FloerAnalysis.MOV.exists_disc_lower (M := N) (K := ∅) (U := U) (V := V)
    (ψ := φ) ⟨hB.mem_maximalAtlas, fun y _ => hB.mem_target y, hB.mem_iff, hB.mem_iff_out,
      disjoint_empty _⟩ c hc ⟨⟨F, hF⟩, by rw [sdiff_empty]; exact hFU, hFc⟩
  exact ⟨G, G.continuous, fun x hx => (hG hx).1, hGc⟩

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The surface of a side off the old circles and off the centre of a bend is connected. -/
theorem isPreconnected_frontier_sdiff_point {S : Type*} [TopologicalSpace S] [T1Space S]
    [ChartedSpace ℂ S] {ι : S → M} (hι : IsEmbedding ι) (hr : range ι = frontier U) {K : Set M}
    (hK : IsClosed K) (hc : IsPreconnected (frontier U \ K)) {q : M} (hq : q ∈ frontier U) :
    IsPreconnected ((frontier U \ K) \ {q}) := by
  obtain ⟨p, rfl⟩ := hr.ge hq
  have h1 : ι '' (ι ⁻¹' K)ᶜ = frontier U \ K := by
    rw [← preimage_compl, image_preimage_eq_range_inter, hr]
    rfl
  have h2 : IsPreconnected ((ι ⁻¹' K)ᶜ \ {p}) :=
    FloerAnalysis.MOV.isPreconnected_sdiff_singleton (hK.preimage hι.continuous).isOpen_compl
      (hι.toIsInducing.isPreconnected_image.1 (h1.symm ▸ hc)) p
  have h3 := h2.image ι hι.continuous.continuousOn
  rwa [image_sdiff hι.injective, h1, image_singleton] at h3

/-- **The attaching circles of a bend** are the old ones and the oval. -/
theorem isAttachingCircles_bend (hB : IsBendIn U V φ) (o : Manifold.Orientation (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting (g + 1) (closure V) Vᶜ)
    {S : Type*} [TopologicalSpace S] [T1Space S] [ChartedSpace ℂ S] {ι : S → M}
    (hι : IsEmbedding ι) (hr : range ι = frontier U)
    (ha : Manifold3.IsAttachingCircles (closure U) Uᶜ α)
    (hα : ∀ i, Disjoint φ.source (range (α i))) (hc : IsEmbedding c)
    (hcr : range c = φ.symm '' range (ovalLoop 1 1)) :
    Manifold3.IsAttachingCircles (closure V) Vᶜ (Fin.cons c α) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  have hU : frontier U = closure U ∩ Uᶜ := by rw [hB.isFlatSide.isOpen.frontier_eq, sdiff_eq]
  have hV : frontier V = closure V ∩ Vᶜ := hB.closure_inter_compl.symm
  have hcs : range c ⊆ φ.source := by
    rw [hcr]
    rintro _ ⟨y, -, rfl⟩
    exact φ.map_target (hB.mem_target y)
  have hlev : ∀ {σ : ℝ} {i : Fin 3}, (i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) → ∀ u,
      φ.symm (ovalLoop σ i u) ∈ frontier V := fun hi u =>
    hB.symm_mem_frontier_bend (ovalLoop_spec hi u).1
  have hcV : range c ⊆ closure V ∩ Vᶜ := by
    rw [hcr, ← hV]
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact hlev (.inl ⟨rfl, rfl⟩) u
  have hαV : ∀ i, range (α i) ⊆ closure V ∩ Vᶜ := fun i x hx => by
    have hxs : x ∉ φ.source := disjoint_right.1 (hα i) hx
    rw [← hV, hB.mem_frontier_out hxs, hU]
    exact h2 i hx
  refine ⟨Fin.cases hc h1, Fin.cases hcV hαV, ?_, ?_, ?_⟩
  · refine fun i j => Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j _ => ?_) j)
      (fun i => Fin.cases (fun _ => ?_) (fun j hij => ?_) j) i
    · exact (hα j).mono_left hcs
    · exact ((hα i).mono_left hcs).symm
    · exact h3 fun h => hij (congrArg Fin.succ h)
  · refine Fin.cases ?_ fun i => ?_
    · obtain ⟨G, hG, hGV, hG1, hGc⟩ := hB.exists_lower_disc
      have hloop : IsEmbedding fun u => φ.symm (ovalLoop 1 1 u) :=
        (Continuous.isClosedEmbedding (hB.continuous_symm.comp
          (FloerAnalysis.BendLevel.contMDiff_ovalLoop 1 1).continuous)
          (hB.injective_symm.comp (injective_ovalLoop (by norm_num) (by decide)))).isEmbedding
      obtain ⟨G', hG', hr', hz', hc'⟩ := Manifold3.exists_disc_of_range_eq hloop hc
        (hcr.trans (range_comp _ _).symm) hG hGc
      refine ⟨G', hG', hr'.le.trans hGV, fun z => ?_, hc'⟩
      obtain ⟨z', hz, hn⟩ := hz' z
      rw [hz, hG1, hn]
    · obtain ⟨F, hF, hFU, -, hFc⟩ := h4 i
      obtain ⟨G, hG, hGV, hGc⟩ := exists_pushed_disc hB o (hα i) hF.continuous hFU hFc
      exact Bridge.exists_attachingDisc hs (h1 i) (hαV i) hG hGV hGc
  · have hK : IsClosed (⋃ i, range (α i)) := isClosed_iUnion_of_finite fun i =>
      (isCompact_range (h1 i).continuous).isClosed
    have hφK : Disjoint φ.source (⋃ i, range (α i)) := disjoint_iUnion_right.2 hα
    have h0 : φ.symm 0 ∈ frontier U := by
      rw [hB.mem_frontier_iff (φ.map_target (hB.mem_target 0)), φ.right_inv (hB.mem_target 0)]
      show flat 1 (-1) 0 = 0
      simp [flat]
    rw [← hU] at h5
    have key := isPreconnected_frontier_sdiff_off hB hK hφK h5.isPreconnected
      (isPreconnected_frontier_sdiff_point hι hr hK h5.isPreconnected h0)
      (subset_union_left.trans ovals_eq.le : range (ovalLoop 1 1) ⊆ ovals)
    have hset : (closure V ∩ Vᶜ) \ ⋃ i, range ((Fin.cons c α : Fin (g + 1) → Circle → M) i) =
        (frontier V \ ⋃ i, range (α i)) \ φ.symm '' range (ovalLoop 1 1) := by
      rw [← hV, sdiff_sdiff_left, ← hcr]
      refine congrArg _ (ext fun x => ?_)
      simp [Fin.exists_fin_succ, or_comm]
    rw [hset]
    refine ⟨⟨φ.symm (ovalLoop (-1) 2 1), ⟨hlev (.inr ⟨rfl, rfl⟩) 1, fun h =>
      disjoint_left.1 hφK (φ.map_target (hB.mem_target _)) h⟩, ?_⟩, key⟩
    rintro ⟨y, hy, e⟩
    have h2 : ovalLoop (-1) 2 1 ∈ range (ovalLoop 1 1) ∩ range (ovalLoop (-1) 2) :=
      ⟨hB.injective_symm e ▸ hy, mem_range_self 1⟩
    rw [inter_ovalLoop, mem_singleton_iff, ← ovalLoop_neg_one (-1) 2] at h2
    have h3 := congrArg Subtype.val (injective_ovalLoop (by norm_num) (by decide) h2)
    norm_num at h3

end FurtherProofs.KuperbergFramed
