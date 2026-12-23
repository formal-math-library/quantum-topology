/-
The action of the morphisms of marked surfaces on the preferred frames of the ghost vacua.
-/
import Canon.Lemmas.FurtherNotions.Ghost.GhostFactor
import Canon.Lemmas.FurtherNotions.Ghost.Naturality

/-!
# Morphisms and preferred frames

A morphism of marked surfaces carries the preferred frame of the first Lagrangian subgroup to a
multiple of that of the second.  The multiple is the action on the first power of the ghost theory,
up to quarter turns, and its fourth power is the action on the fourth.

## Main results

* `FurtherNotions.Ghost.IsPreferredFrame.pushVacuum_eq_smul`: the image of a preferred frame.
* `FurtherNotions.Ghost.IsPreferredFrame.pushVacuum_pow_four`: its fourth power.
-/

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks

noncomputable section

namespace FurtherNotions.Ghost

variable {S T : MarkedSurface} {f : S.Morphism T} {φ : Morphism.MarkedDiffeo S T}
  {m : ℕ} {c : PointedCurve S m} {c' : PointedCurve T m}
  {e : Module.Dual ℂ (Fock (PointIndex S m))} {e' : Module.Dual ℂ (Fock (PointIndex T m))}

/-- **A morphism carries the preferred frame** of the first subgroup to its action on the first power
of the ghost theory times that of the second, up to quarter turns: one for each dimension in which
the subgroups differ and one for each unit of the integer. -/
theorem IsPreferredFrame.pushVacuum_eq_smul (he : IsPreferredFrame c S.lagrangian e)
    (hφ : Quot.mk _ φ = f.isotopyClass) (h : PointedCurve.IsImage φ c c')
    (he' : IsPreferredFrame c' T.lagrangian e') {k : ℕ}
    (hk : Module.finrank ℤ ↥(Morphism.push f.isotopyClass S.lagrangian ⊓ T.lagrangian) + k =
      Module.finrank ℤ (Morphism.push f.isotopyClass S.lagrangian)) :
    pushVacuum φ m e = (Complex.I ^ (k + f.weight) * ghostFactor 1 f c') • e' ∨
      pushVacuum φ m e = -(Complex.I ^ (k + f.weight) * ghostFactor 1 f c') • e' := by
  have hz : Complex.I ^ (k + f.weight) * ghostFactor 1 f c' = Complex.I ^ k * Complex.exp
      (frameLogarithm c' ⟨_, isCupLagrangian_push f.isotopyClass S.isIntegralLagrangian⟩
        ⟨_, T.isIntegralLagrangian⟩) := by
    have hI : Complex.I ^ f.weight = Complex.exp (f.weight * (Real.pi / 2 * Complex.I)) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]
    rw [ghostFactor, one_mul, zpow_add₀ Complex.I_ne_zero, zpow_natCast, mul_assoc, hI,
      ← Complex.exp_add]
    congr 2
    ring
  have he₁ := he.image h
  rw [hφ] at he₁
  rw [hz]
  exact ((isFrameLogarithm_frameLogarithm c').1 ⟨_, isCupLagrangian_push f.isotopyClass
    S.isIntegralLagrangian⟩ ⟨_, T.isIntegralLagrangian⟩ k hk).2 _ _ he₁ he'

/-- **The fourth power of the ghost theory** is the fourth power of the change of the preferred
frames, without any choice. -/
theorem IsPreferredFrame.pushVacuum_pow_four (he : IsPreferredFrame c S.lagrangian e)
    (hφ : Quot.mk _ φ = f.isotopyClass) (h : PointedCurve.IsImage φ c c')
    (he' : IsPreferredFrame c' T.lagrangian e') (v : Fock (PointIndex T m)) :
    pushVacuum φ m e v ^ 4 = ghostFactor 4 f c' * e' v ^ 4 := by
  have hΛ := isFrameExponent_frameLogarithm c'
    ⟨_, isCupLagrangian_push f.isotopyClass S.isIntegralLagrangian⟩ ⟨_, T.isIntegralLagrangian⟩
  have he₁ := he.image h
  rw [hφ] at he₁
  rw [he₁.pow_four hΛ he' v, ghostFactor_eq 4 hΛ]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨f.weight, ?_⟩
  ring

end FurtherNotions.Ghost

end
