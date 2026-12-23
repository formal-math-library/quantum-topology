/-
The bend of a surface in a chart onto all of space.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentDiagram.Press
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LevelSurface

/-!
# Bends in charts onto all of space

The chart of a bent surface contains a ball about which nothing is known outside. Space pressed into
this ball gives a chart onto all of space in which the surface is bent.

## Main results

* `FurtherProofs.KuperbergFramed.IsBentSurface.exists_isBendIn`.
-/

open Set Metric Function Canon.BirthModel FloerAnalysis.Grid
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {h h' : M → ℝ}
  {ψ : OpenPartialHomeomorph M Space}

omit [T2Space M] in
/-- The bend of a surface, in a chart onto all of space. -/
theorem IsBentSurface.exists_isBendIn (hb : IsBentSurface h h' ψ)
    (hU : Bridge.Stable.IsFlatSide {p | h p < 0}) :
    ∃ φ : OpenPartialHomeomorph M Space, IsBendIn {p | h p < 0} {p | h' p < 0} φ ∧
      φ.source ⊆ ψ.source ∧ ∀ y, ‖y‖ ≤ 46 → φ.symm y = ψ.symm y := by
  obtain ⟨Ψ, hΨ, hΨi, hΨb, hΨ0, hΨs⟩ := exists_press
  have ht : ∀ y, Ψ y ∈ ψ.target := fun y => hb.closedBall_subset (mem_closedBall_zero_iff.2 (hΨb y))
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y => ψ.symm (Ψ y) := fun y =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (hΨ y)
      (Manifold.isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas (ht y))
  have hi : Injective fun y => ψ.symm (Ψ y) := fun y z e => hΨi (ψ.symm.injOn (ht y) (ht z) e)
  obtain ⟨φ, hφ, hs, htφ, hφv⟩ := exists_chart_of_ball hd hi
  have hsymm : ∀ y, φ.symm y = ψ.symm (Ψ y) := fun y => by
    have hy : ψ.symm (Ψ y) ∈ φ.source := hs ▸ mem_range_self y
    rw [← φ.left_inv hy, hφv]
  have hfar : ∀ y : Space, 46 < ‖y‖ → height 1 (-1) 0 y = flat 1 (-1) y := fun y hy =>
    height_zero_eq_flat 1 (-1) (by nlinarith)
  refine ⟨φ, ⟨hU, hφ, htφ, fun x hx => ?_, fun x hx => ?_⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, rfl⟩ := hs ▸ hx
    have hy := mem_closedBall_zero_iff.2 (hΨb y)
    refine ⟨?_, ?_⟩
    · rw [hφv, mem_ofPred_eq, ← sign_eq_neg_one_iff, hb.sign_eq _ hy, hΨs, sign_eq_neg_one_iff]
    · rw [hφv, mem_ofPred_eq, ← sign_eq_neg_one_iff, hb.sign_bent _ hy, ← sign_eq_neg_one_iff]
      rcases le_or_gt ‖y‖ 46 with h46 | h46
      · rw [hΨ0 y h46]
      · have hΨ46 : 46 < ‖Ψ y‖ := by
          by_contra! hle
          exact h46.not_ge (hΨi (hΨ0 _ hle) ▸ hle)
        rw [hfar _ h46, hfar _ hΨ46, hΨs]
  · have hx46 : ∀ y, ‖y‖ ≤ 46 → ψ.symm y ≠ x := fun y hy e => hx (by
      rw [hs, ← e]
      exact ⟨y, congrArg ψ.symm (hΨ0 y hy)⟩)
    rw [mem_ofPred_eq, mem_ofPred_eq, ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff]
    by_cases hx64 : x ∈ ψ.symm '' closedBall 0 64
    · obtain ⟨y, hy, rfl⟩ := hx64
      have hy' := closedBall_subset_closedBall (by norm_num : (64 : ℝ) ≤ 128) hy
      rw [hb.sign_eq y hy', hb.sign_bent y hy', hfar y (not_le.1 fun h46 => hx46 y h46 rfl)]
    · rw [hb.sign_out x hx64]
  · rw [hs]
    rintro _ ⟨y, rfl⟩
    exact ψ.map_target (ht y)
  · rw [hsymm, hΨ0 y hy]

end FurtherProofs.KuperbergFramed
