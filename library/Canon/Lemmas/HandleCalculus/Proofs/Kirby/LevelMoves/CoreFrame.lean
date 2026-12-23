/-
Tubes of new cores turned to the middle line.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic

/-!
# The turned tubes of new cores are tubes

The turn and the scale of `HandleCalculus.coreFrame` are an invertible linear change of the
coordinates, so a system of tubes of period one gives tubes of period `2π`.

## Main results

* `HandleCalculus.isTubes_coreFrame`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

/-- A system of tubes, turned to the middle line, is tubes of period `2π`. -/
theorem isTubes_coreFrame {Z : ClosedOrientedManifold 3} {m : ℕ}
    {θ : Fin m → ℝ × ℂ → Z.carrier} (h : Canon.IsTubeSystem θ) :
    Cerf.IsTubes fun l => coreFrame (θ l) := by
  have hc : ((10 / 9 * (4 / π) : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero
  set L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (by positivity))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc))
  have hL : ∀ l, coreFrame (θ l) = θ l ∘ L := fun l => funext fun p => by
    show θ l _ = θ l ((2 * π)⁻¹ • p.1, (((10 / 9 * (4 / π) : ℝ) : ℂ) * Complex.I) • p.2)
    rw [smul_eq_mul, smul_eq_mul, inv_mul_eq_div]
  have hloc : ∀ l p,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (coreFrame (θ l)) p := fun l p => by
    rw [hL, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (L.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := Z.carrier)
      (h.isLocalDiffeomorph l (L p))
  refine ⟨fun l p => (hloc l p).contMDiffAt, fun l t w => ?_,
    fun l p => ((hloc l p).mfderivToContinuousLinearEquiv (by simp)).bijective,
    fun l j s t w w' e => ?_⟩
  · simp only [coreFrame, add_div, div_self two_pi_pos.ne', h.periodic]
  · obtain ⟨hl, hw, k, hk⟩ := h.eq_imp l j _ _ e
    refine ⟨hl, mul_left_cancel₀ hc hw, -k, ?_⟩
    field_simp at hk
    push_cast
    linarith

end HandleCalculus

end
