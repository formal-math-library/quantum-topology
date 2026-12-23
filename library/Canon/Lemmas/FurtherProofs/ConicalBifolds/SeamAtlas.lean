/-
Bifolds in normal coordinates along the seams of a foam are unique.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.BifoldField
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamUnique

/-!
# Bifolds along seams are unique

Two bifolds in normal coordinates along a compact part of a seam, which agree at its ends, are
isomorphic by a homeomorphism which moves only points near the seam and none on it.

## Main result

* `FoamBifolds.exists_homeomorph_isIsoAt_seam`: the homeomorphism.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {S Z K O : Set SpaceTime} {z : SpaceTime} {ψ : SpaceTime → SpaceTime}
  {m : ℝ → Fin 3 → Space} {A A' : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S}

/-- Isomorphic bifolds are quotients in the same coordinates. -/
theorem IsFoldedAt.of_isIsoAt (h : IsFoldedAt A ψ m) (hA : A.IsIsoAt A' id (ψ 0)) :
    IsFoldedAt A' ψ m := by
  obtain ⟨i, φ, hi, hφ, he⟩ := h
  obtain ⟨j, y, hy, hyz⟩ := A'.exists_chart (ψ 0)
  obtain ⟨θ, rfl, hθ, hc⟩ := hA.exists_lift hi (he.self_of_nhds.trans seamChart_zero) hy hyz
  refine ⟨j, θ ∘ φ, hy, hφ.comp (g := θ) _ _ hθ, ?_⟩
  filter_upwards [he, hφ.contMDiffAt.continuousAt.eventually hc] with q h1 h2
  exact h2.trans h1

/-- **Bifolds in normal coordinates along seams are unique.** -/
theorem exists_homeomorph_isIsoAt_seam (hZ : IsClosed Z) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : Z ∩ K ⊆ O) (hs : ∀ z ∈ Z ∩ K, IsSeamAt S Z z)
    (hA : ∀ z ∈ Z ∩ K, ∀ᶠ p in 𝓝 z, p ∈ S → A.IsConicalAt p ∧ A'.IsConicalAt p)
    (hAA' : ∀ z ∈ Z ∩ frontier K, A.IsIsoAt A' id z) :
    ∃ H : SpaceTime ≃ₜ SpaceTime, (∀ x, H x ∈ S ↔ x ∈ S) ∧ (∀ x, x ∉ O ∩ K → H x = x) ∧
      (∀ x ∉ Z, IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ H x) ∧
      ∀ z ∈ Z ∩ K, H z = z ∧ A.IsIsoAt A' H z := by
  obtain ⟨E, G, h1, -⟩ := exists_isRadialData_isFoldedAt (A := A) (E := 0) (G := 0) hZ hK
    isClosed_empty hs (fun z hz => (hA z hz).mono fun p h hp => (h hp).1) fun z hz => hz.2.elim
  obtain ⟨C, hC, hFC, hCA⟩ := exists_compact_between (U := interior {z | A.IsIsoAt A' id z})
    ((hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset).inter_left hZ)
    isOpen_interior fun z hz => mem_interior_iff_mem_nhds.2 (hAA' z hz).eventually
  obtain ⟨E', G', h2, h3⟩ := exists_isRadialData_isFoldedAt (A := A') hZ hK hC.isClosed hs
    (fun z hz => (hA z hz).mono fun p h hp => (h hp).2) fun z hz => by
      obtain ⟨h3, ψ, m, rfl, h4, h5⟩ := h1 z hz.1
      exact ⟨h3, ψ, m, rfl, h4, h5.of_isIsoAt (interior_subset (hCA hz.2) : _ ∈ {z | _})⟩
  obtain ⟨H, h4, h5, h6, h7⟩ := exists_homeomorph_isFoldMap hZ hK hO hKO hs
    (fun z hz => (h1 z hz).1) (fun z hz => (h2 z hz).1) fun z hz =>
      h3 z ⟨⟨hz.1, hK.isClosed.frontier_subset hz.2⟩, interior_subset (hFC hz)⟩
  refine ⟨H, h4, h5, h6, fun z hz => ⟨(h7 z hz).1, ?_⟩⟩
  obtain ⟨-, ψ, m, rfl, h8, h9⟩ := h1 z hz
  obtain ⟨-, ψ', m', h10, h11, h12⟩ := h2 _ hz
  exact ((h7 _ hz).2 ψ m ψ' m' rfl h10 h8 h11).isIsoAt h9 h12

end FoamBifolds
