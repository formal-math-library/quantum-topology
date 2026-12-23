/-
The level above the zeros of index at most one is a connected three-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Tubed
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.CutSublevel
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.LevelSlice

/-!
# Copies of the level

The level of a cut with exactly the zeros of index at most one below it is the boundary of the
image of a model, so it is connected; it is a closed oriented three-manifold.

## Main results

* `HandleCalculus.Trisect.isConnected_level`: the level is connected.
* `HandleCalculus.Trisect.exists_connected_levelCopy`: the three-manifold.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] {f h : M → ℝ} {X : M → E4}

/-- The level of a cut with exactly the zeros of index at most one below it is connected. -/
theorem isConnected_level (o : ManifoldOrientation (𝓡 4) M) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i)
    (hh : IsFlowCut X h) (hlow : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1)) :
    IsConnected {x | h x = 0} := by
  obtain ⟨k, G, hG, hGi, hGe⟩ := exists_model_image_of_isFlowCut o hf hX hlin hh hlow
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  set P : Set E4 := Trisection.model k
  have hP : IsCompact P := Model.isCompact_model k
  have hloc : ∀ x ∈ P, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G x := fun x hx => hG ⟨x, hx⟩
  -- `G` is injective near the model
  obtain ⟨U, hU, hUi⟩ :=
      hGi.exists_mem_nhdsSet hP (fun x hx => (hloc x hx).contMDiffAt.continuousAt)
    fun x hx => by
      obtain ⟨Φ, hxΦ, heq⟩ := hloc x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun y hy z hz e =>
        Φ.toPartialEquiv.injOn hy hz (by rwa [← heq hy, ← heq hz])⟩
  have hopen : ∀ x ∈ P, map G (𝓝 x) = 𝓝 (G x) := fun x hx => by
    obtain ⟨Φ, hxΦ, heq⟩ := hloc x hx
    rw [heq hxΦ]
    refine Eq.trans ?_ (Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ)
    exact map_congr (eventually_of_mem (Φ.open_source.mem_nhds hxΦ) fun y hy => heq hy)
  have himg : G '' frontier P = {x | h x = 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxP : x ∈ P := hP.isClosed.frontier_subset hx
      have hle : h (G x) ≤ 0 := hGe.subset ⟨x, hxP, rfl⟩
      refine hle.eq_of_not_lt fun hlt => hx.2 ?_
      have hnear : G ⁻¹' {y | h y < 0} ∈ 𝓝 x := (hloc x hxP).contMDiffAt.continuousAt
        ((isOpen_lt hh.contMDiff.continuous continuous_const).mem_nhds hlt)
      have hUx : U ∈ 𝓝 x := nhds_le_nhdsSet hxP hU
      refine mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem hnear hUx) fun z hz => ?_)
      obtain ⟨z', hz', e⟩ := hGe.symm.subset (show h (G z) ≤ 0 from le_of_lt hz.1)
      exact hUi (subset_of_mem_nhdsSet hU hz') hz.2 e ▸ hz'
    · intro (hy : h y = 0)
      obtain ⟨x, hx, rfl⟩ := hGe.symm.subset (show h y ≤ 0 from hy.le)
      refine ⟨x, ⟨subset_closure hx, fun hi => ?_⟩, rfl⟩
      have hmem : {y | h y ≤ 0} ∈ 𝓝 (G x) := by
        rw [← hopen x hx, ← hGe]
        exact image_mem_map (mem_interior_iff_mem_nhds.1 hi)
      have hlim : Tendsto (fun t => φ t (G x)) (𝓝[>] (0 : ℝ)) (𝓝 (G x)) :=
        ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 _
          (hφ.map_zero _)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((hlim.eventually_mem hmem).and self_mem_nhdsWithin).exists
      have := hh.pos_of_lt hφ (s := 0) (by rw [hφ.map_zero, hy]) ht0
      exact absurd ht this.not_ge
  rw [← himg]
  exact (Model.isPathConnected_frontier k).isConnected.image _ fun x hx =>
    (hloc x (hP.isClosed.frontier_subset hx)).contMDiffAt.continuousAt.continuousWithinAt

/-- The level of a cut with exactly the zeros of index at most one below it has a copy which is a
connected closed oriented three-manifold. -/
theorem exists_connected_levelCopy (o : ManifoldOrientation (𝓡 4) M)
    (hf : IsMorseFunction (𝓡 4) f) (hX : IsPseudoGradient f X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (hh : IsFlowCut X h)
    (hlow : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1)) :
    ∃ (N : ClosedOrientedManifold 3) (κ : N.carrier → M),
      ConnectedSpace N.carrier ∧ IsLevelCopy κ h := by
  obtain ⟨N, κ, hsl, hemb, hlev⟩ := exists_isFlowSlice_level o hh.contMDiff 0 hh.pos
  have hlev' : range κ = {x | h x = 0} := hlev.trans (by ext; simp)
  refine ⟨N, κ, ?_, hsl.contMDiff, hemb.injective, fun q u v huv => ?_, hlev'⟩
  · have hc : IsConnected (range κ) := hlev' ▸ isConnected_level o hf hX hlin hh hlow
    have := isConnected_iff_connectedSpace.1 hc
    exact hemb.toHomeomorph.symm.surjective.connectedSpace hemb.toHomeomorph.symm.continuous
  · refine sub_eq_zero.1 (hsl.eq_zero_of_differential_eq (y := q) (w := u - v) (r := 0) ?_)
    exact ((differential (𝓡 3) (𝓡 4) κ q).map_sub u v).trans
      ((sub_eq_zero.2 huv).trans (zero_smul ℝ _).symm)

end HandleCalculus.Trisect

end
