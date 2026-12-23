/-
Legendrian curves that meet the skeleton of a page in one point.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SkeletonPosition

/-!
# Curves through a point of the skeleton

Two bouquets of Legendrian curves with a common vertex may meet elsewhere.  One of them, the
skeleton of a page, is left in place; the other one is moved off it, except near the vertex.

## Main results

* `ContactClass.BandedPlane.IsSlabChart.exists_isContactIsotopy_skeleton`
-/

open Set Filter Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M} {τ : M → ℝ} {q : M → Y}

/-- **Legendrian curves are moved off the skeleton of a page** by a contact isotopy that rests near
a point `w` of the skeleton, if they meet the skeleton near `w` in `w` only.  The compact set `A` is
the skeleton of one page of the slab. -/
theorem BandedPlane.IsSlabChart.exists_isContactIsotopy_skeleton
    (hW : B.IsSlabChart lam α C W τ q) (hlam : B.IsLiouville lam) (hα : IsContactForm o α)
    {A : Set M} (hA : IsCompact A) (hAW : A ⊆ W) {c : ℝ}
    (hAc : ∀ x ∈ A, τ x = c ∧ q x ∈ B.skeleton) {κ : Type*} [Finite κ] {γ : κ → ℝ → M}
    (hγ : ∀ k, IsLegendrianCurve α (γ k)) {K : Set ℝ} (hK : IsCompact K) {w : M}
    (hw : ∀ᶠ x in 𝓝 w, x ∈ A → (∃ k, ∃ s ∈ K, γ k s = x) → x = w) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ᶠ x in 𝓝 w, ∀ t, Φ t x = x) ∧
      ∀ k, ∀ s ∈ K, Φ 1 (γ k s) ∈ A → Φ 1 (γ k s) = w := by
  set G : Set M := ⋃ k, γ k '' K
  have hG : IsClosed G := isClosed_iUnion_of_finite fun k =>
    (hK.image (hγ k).contMDiff.continuous).isClosed
  obtain ⟨N₁, hN₁, hN₁c, hN₁w⟩ := exists_mem_nhds_isClosed_subset hw
  obtain ⟨N₂, hN₂, hN₂c, hN₂N⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hN₁)
  -- the part of the skeleton near the point, off a smaller neighbourhood
  set Q : Set M := (A ∩ N₁) \ interior N₂
  have hQ : IsClosed Q := (hA.isClosed.inter hN₁c).sdiff isOpen_interior
  have hQG : ∀ x ∈ Q, x ∉ G := fun x hx hxG => by
    obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.1 hxG
    have h1 : γ k s = w := hN₁w hx.1.2 hx.1.1 ⟨k, s, hs, rfl⟩
    exact hx.2 (h1 ▸ mem_interior_iff_mem_nhds.2 hN₂)
  obtain ⟨Φ, hΦ, hΦN, hΦO, hΦγ⟩ := hW.exists_isContactIsotopy_resting hlam hα
    (hA.diff isOpen_interior (t := interior N₁)) (sdiff_subset.trans hAW)
    (fun x hx => (hAc x hx.1).1) hN₂c (disjoint_left.2 fun x hx hx' => hx'.2 (hN₂N hx))
    (O := (G ×ˢ Q)ᶜ) (hG.prod hQ).isOpen_compl (fun x hx => hQG x hx.2 hx.1) hγ
  refine ⟨Φ, hΦ, ?_, fun k s hs hy => ?_⟩
  · exact hΦN.filter_mono (nhds_le_nhdsSet (mem_of_mem_nhds hN₂))
  · by_cases h1 : Φ 1 (γ k s) ∈ interior N₁
    swap
    · exact absurd (hAc _ hy).2 (hΦγ k s ⟨hy, h1⟩)
    by_cases h2 : Φ 1 (γ k s) ∈ interior N₂
    · have h3 := (eventually_nhdsSet_iff_forall.1 hΦN _ (interior_subset h2)).self_of_nhds 1
      exact hN₁w (interior_subset h1) hy ⟨k, s, hs, ((Φ 1).injective h3).symm⟩
    · exact absurd ⟨mem_iUnion.2 ⟨k, s, hs, rfl⟩, ⟨hy, interior_subset h1⟩, h2⟩ (hΦO (γ k s))

end ContactClass
