/-
Trisection charts at the surface of a wall system.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocallyTrisected
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.SoftPieces

/-!
# Charts at the surface of walls

The pieces of a wall system with connected surface are locally trisected: a sector tube of the
straightened walls gives trisection charts at each point of the surface.

## Main results

* `HandleCalculus.Trisect.IsWallSystem.exists_chart`: the charts.
* `HandleCalculus.Trisect.IsWallSystem.isLocallyTrisected`.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {W : WallTriple M}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- At each point of the surface of a wall system there is a trisection chart of the pieces. -/
theorem IsWallSystem.exists_chart (h : IsWallSystem X φ W) {x : M} (hx : x ∈ ⋂ c, W.piece c) :
    ∃ ψ, IsTrisectionChart W.piece ψ ∧ ψ 0 = x := by
  obtain ⟨W', hW', hst, hpiece, -, -, -⟩ := h.exists_isStraight
  obtain ⟨S, _, _, _, _, _, Φ, ρ, hρ, hΦ, -⟩ := hW'.isRegular.exists_sectorTube hst
  rw [hpiece] at hΦ
  rw [hΦ.iInter_eq] at hx
  obtain ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩ := hx
  obtain ⟨r, hr, -, hψ, -⟩ := hΦ.exists_chart y isOpen_univ (mem_univ _)
  refine ⟨_, hψ, ?_⟩
  simp [tubePoint, HandleCalculus.shrink, (chartAt (EuclideanSpace ℝ (Fin 2)) y).left_inv
    (mem_chart_source _ y)]

/-- The pieces of a wall system with connected surface are locally trisected. -/
theorem IsWallSystem.isLocallyTrisected (h : IsWallSystem X φ W) (hS : IsConnected W.surface) :
    IsLocallyTrisected W.piece :=
  ⟨fun _ hx => h.exists_chart hx, h.isRegular.iInter_piece ▸ hS⟩

end HandleCalculus.Trisect

end
