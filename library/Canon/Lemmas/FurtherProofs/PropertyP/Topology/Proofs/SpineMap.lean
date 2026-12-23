/-
A map to the circle next to a side is extended along the level of another map.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CircleExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LevelClosure

/-!
# Extension along a level

A closed surface contains the level `-1` of a map `E` away from a side.  If this part of the level
is connected, a map to the circle next to the side extends to a smooth function that vanishes
neither next to the side nor on the level.

## Main results

* `FurtherProofs.PropertyP.IsLevelClosure.exists_extension`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {H : N → ℝ} {E χ : N → ℂ} {j : S → N}

/-- **Extension along a level.**  The map `χ` on the open set `U` is kept on the closed set `Q`,
which contains all points where the function `H` does not vanish, and extends without zeros along
the level `-1` of `E`, whose part `W` is connected. -/
theorem IsLevelClosure.exists_extension (o : Manifold.Orientation (𝓡 2) S)
    (hj : IsLevelClosure H E j) {W U P Q : Set N} (hW : IsOpen W) (hW0 : ∀ y ∈ W, H y = 0)
    (hWc : IsPreconnected (W ∩ {y | E y = -1})) (hU : IsOpen U)
    (hχ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ U) (hχ1 : ∀ y ∈ U, ‖χ y‖ = 1) (hP : IsOpen P)
    (hPU : P ⊆ U) (hPW : Disjoint P W) (hQ : IsClosed Q) (hQP : Q ⊆ P) (hQH : ∀ y ∉ Q, H y = 0)
    (hEW : ∀ y, E y = -1 → y ∈ W ∪ U) :
    ∃ G : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G ∧ (∀ y ∈ Q, G y = χ y) ∧
      ∀ y, (H y = 0 → E y = -1) → G y ≠ 0 := by
  have hjc := hj.contMDiff.continuous
  have hemb := hjc.isClosedEmbedding hj.injective
  -- the map on the surface
  have hΩc := hj.isPreconnected_preimage hW0 hWc
  have hKU : (j ⁻¹' W)ᶜ ⊆ j ⁻¹' U := fun s hs => by
    by_cases h : j s ∈ Q
    · exact hPU (hQP h)
    · exact (hEW _ (hj.apply_eq s (hQH _ h))).resolve_left hs
  obtain ⟨F, hF, hF1, hFχ⟩ := exists_extension_of_isPreconnected_compl o
    (hW.preimage hjc).isClosed_compl (hU.preimage hjc) hKU (by rwa [compl_compl])
    (hχ.comp hj.contMDiff.contMDiffOn fun s hs => hs) fun s hs => hχ1 _ hs
  have hFP : ∀ s, j s ∈ P → F s = χ (j s) := fun s hs =>
    (eventually_nhdsSet_iff_forall.1 hFχ s fun h => disjoint_left.1 hPW hs h).self_of_nhds
  -- the smooth function
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (t := fun x => {v : ℂ | (x ∈ Q → v = χ x) ∧ ∀ s, j s = x → v ∈ ball (F s) 1})
    (fun x v hv w hw a b ha hb hab => ⟨fun h => by
      rw [hv.1 h, hw.1 h, ← add_smul, hab, one_smul], fun s hs =>
      convex_ball _ _ (hv.2 s hs) (hw.2 s hs) ha hb hab⟩) fun x => by
      by_cases hx : x ∈ P
      · refine ⟨P, hP.mem_nhds hx, χ, hχ.mono hPU, fun y hy => ⟨fun _ => rfl, ?_⟩⟩
        rintro s rfl
        rw [hFP s hy]
        exact mem_ball_self one_pos
      · obtain ⟨v, hv⟩ : ∃ v : ℂ, ∀ s, j s = x → F s = v := by
          by_cases h : ∃ s, j s = x
          · obtain ⟨s, rfl⟩ := h
            exact ⟨F s, fun s' hs' => by rw [hj.injective hs']⟩
          · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ h⟩
        have hC : IsClosed (j '' {s | 1 ≤ dist v (F s)}) := hemb.isClosedMap _
          (isClosed_le continuous_const (continuous_const.dist hF.continuous))
        refine ⟨Qᶜ ∩ (j '' {s | 1 ≤ dist v (F s)})ᶜ, inter_mem (hQ.isOpen_compl.mem_nhds
          fun h => hx (hQP h)) (hC.isOpen_compl.mem_nhds ?_), fun _ => v, contMDiffOn_const,
          fun y hy => ⟨fun h => absurd h hy.1, ?_⟩⟩
        · rintro ⟨s, hs, hsx⟩
          rw [mem_ofPred_eq, hv s hsx, dist_self] at hs
          exact hs.not_gt one_pos
        · rintro s rfl
          exact not_le.1 fun h : 1 ≤ dist v (F s) => hy.2 ⟨s, h, rfl⟩
  refine ⟨G, G.contMDiff, fun y hy => (hG y).1 hy, fun y hy h0 => ?_⟩
  by_cases h : y ∈ Q
  · have h1 := hχ1 y (hPU (hQP h))
    rw [← (hG y).1 h, h0, norm_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨s, hs⟩ := hj.exists_eq y (hy (hQH y h)) (hQH y h)
    have h1 := (hG y).2 s hs
    rw [h0, mem_ball, dist_comm, dist_zero_right, hF1] at h1
    exact lt_irrefl _ h1

end FurtherProofs.PropertyP

end
