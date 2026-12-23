/-
3-manifolds cut along a surface and glued again after any homeomorphism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.IsotopicRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDiffeomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegluingExists

/-!
# Regluing after a homeomorphism

A closed oriented 3-manifold can be cut along a closed surface and glued again after any
homeomorphism of the surface that keeps the orientation, since it is isotopic to a diffeomorphism.

## Main results

* `FurtherProofs.InstantonKnot.exists_isReglued`: the reglued manifold.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A closed oriented 3-manifold can be cut along a surface and glued again after any homeomorphism
that keeps the orientation. -/
theorem exists_isReglued [CompactSpace S] [T2Space S] {g : ℕ} (s : Surface.ClosedOriented S g)
    (oY : Manifold.Orientation (𝓡 3) Y) {u : S × ℝ → Y} (hu : IsOpenEmbedding u)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (ho : (s.orientation.prod Manifold3.realLine).Preserves oY u) {φ : S ≃ₜ S}
    (hφ : s.orientation.HomeomorphPreserves s.orientation φ) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (oZ : Manifold.Orientation (𝓡 3) Z) (v : S × ℝ → Z) (Ψ : Y ≃ Z),
      T2Space Z ∧ CompactSpace Z ∧ IsReglued u v φ Ψ ∧ ∀ y ∉ u '' (univ ×ˢ Icc 0 1),
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y ∧ oY.PreservesAt oZ Ψ y := by
  obtain ⟨f, hf, -, H, h0, h1, hH⟩ := exists_diffeomorph_isotopic s hφ finite_empty
  obtain ⟨Z, _, _, _, oZ, v, Ψ, hZ, hZ', h⟩ := exists_isSmoothlyReglued s.orientation oY hu hs ho hf
  have hc : IsClosed (u '' (univ ×ˢ Icc 0 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
  obtain ⟨v', Ψ', h', -, -, hΨ⟩ := h.toIsReglued.exists_isReglued hc h0 h1 hH
  refine ⟨Z, _, _, inferInstance, oZ, v', Ψ', hZ, hZ', h', fun y hy => ?_⟩
  have hy' : y ∉ range fun p => u (p, 0) := fun ⟨p, hp⟩ => hy ⟨(p, 0), ⟨trivial, by simp⟩, hp⟩
  have he : Ψ =ᶠ[𝓝 y] Ψ' := by
    filter_upwards [hc.isOpen_compl.mem_nhds hy] with x hx
    exact (hΨ x fun h => hx (image_mono (prod_mono_right Ioo_subset_Icc_self) h)).symm
  exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt y hy') he,
    (h.preservesAt y hy').congr_of_eventuallyEq he⟩

end FurtherProofs.InstantonKnot
