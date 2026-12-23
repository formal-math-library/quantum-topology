/-
A smooth family of regular wall triples carries its first pieces to its last.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.StableEquivalence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Isotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Carried along a family

The map which follows a smooth family of regular wall triples is isotopic to the identity, so it
preserves every orientation.

## Main results

* `HandleCalculus.Trisect.WallTriple.IsSmoothFamily.isCarried`: the first pieces are carried to the
  last.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect.WallTriple.IsSmoothFamily

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- The pieces of the first triple of a regular family are carried to those of the last by an
orientation-preserving diffeomorphism. -/
theorem isCarried {W : ℝ → WallTriple M} (hW : IsSmoothFamily W)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, (W u).IsRegular) (o : Manifold.Orientation (𝓡 4) M) :
    IsCarried o (W 0).piece (W 1).piece := by
  obtain ⟨Φ, σ, hΦ, -, hΦ0, -, -, hσ, hc⟩ := hW.exists_isotopy h
  exact ⟨Φ 1, o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext hΦ0) 1,
    fun c => (hc 1 c).trans (by rw [hσ])⟩

end HandleCalculus.Trisect.WallTriple.IsSmoothFamily

end
