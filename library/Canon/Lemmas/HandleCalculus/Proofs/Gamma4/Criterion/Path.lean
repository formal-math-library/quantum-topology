import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Coordinates
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy

/-!
# Paths to positive diffeomorphisms

Every orientation-preserving diffeomorphism of space is the end of a path of diffeomorphisms from
the identity.

## Main results

* `HandleCalculus.Gamma4.IsPositive.exists_path`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **An orientation-preserving diffeomorphism of space is the end of a path from the
identity.** -/
theorem IsPositive.exists_path {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hφ : IsPositive φ) :
    ∃ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ ∧ (∀ p, Φ 0 p = p) ∧ ∀ p, Φ 1 p = φ p := by
  obtain ⟨ψ, hψ⟩ := Canon.AmbientIsotopy.exists_eq_of_det_pos (Φ := pullCoord φ)
    (Ψ := (pullCoord φ).symm) (pullCoord φ).contMDiff.contDiff
    (pullCoord φ).symm.contMDiff.contDiff (pullCoord φ).symm_apply_apply
    (pullCoord φ).apply_symm_apply (hφ.det_pullCoord 0)
  let P : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t =>
    ⟨⟨ψ.toFun t, ψ.invFun t, ψ.left_inv t, ψ.right_inv t⟩,
      (ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
      (ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  refine ⟨fun t => pushCoord (P t), isDiffeoPath_pushCoord ψ.smooth ψ.smooth_inv, fun p => ?_,
    fun p => ?_⟩
  · show spaceCoord (ψ.toFun 0 (spaceCoord.symm p)) = p
    rw [ψ.map_zero, spaceCoord.apply_symm_apply]
  · show spaceCoord (ψ.toFun 1 (spaceCoord.symm p)) = φ p
    rw [hψ, pullCoord_apply, spaceCoord.apply_symm_apply, spaceCoord.apply_symm_apply]

end HandleCalculus.Gamma4

end
