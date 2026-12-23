import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TorusIndex

/-!
# The index on twisted spaces

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_index_eq`: the index of the linearised equation is
  twice the charge, up to a constant of the space.
* `FurtherProofs.PropertyP.TwistedSpace.exists_index_solution_eq`: the index at a solution.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

namespace TwistedSpace

variable (X : TwistedSpace)

/-- **The index formula**: the constant `c` depends on the space only. -/
theorem exists_index_eq (hX : 0 < X.card) : ∃ c : ℝ,
    ∀ {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {A : Fin 4 → X → ℍ[ℝ]}
      {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)},
      P.HasCompactDomain → IsConnection (𝓡 4) pairTwist A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame) →
      (∃ R, ∀ x, R ≤ X.time x → ∀ i, selfDualCurvature X.isLocalFrameOn A i x = 0) →
      IsLinearization X.isLocalFrameOn P A D →
        IsFredholm D ∧ (D.toLinearMap.index : ℝ) = c + 2 * charge X.isLocalFrameOn A := by
  have : Nonempty (Fin X.card) := ⟨0, hX⟩
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  exact ⟨_, fun hP hA hAb hE hA0 hD => X.isEndSystem.index_eq X.isTwist hasNoInvariants_pairTwist
    (h0 := isConnection_zero _) (hm0 := memLp_top_deformationPotential
      (fun _ => continuous_const) hN (K := 0) (by simp)) hP hA hAb hE hA0 hD⟩

/-- **The index at a solution.** -/
theorem exists_index_solution_eq (hX : 0 < X.card) : ∃ c : ℝ,
    ∀ {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {A : Fin 4 → X → ℍ[ℝ]}
      {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)} {R : ℝ},
      P.HasCompactDomain → P.support ⊆ {x | X.time x ≤ R} → IsSolution X.isLocalFrameOn P A →
      (∃ K, ∀ i x, ‖A i x‖ ≤ K) → IsLinearization X.isLocalFrameOn P A D →
        IsFredholm D ∧ (D.toLinearMap.index : ℝ) = c + 2 * charge X.isLocalFrameOn A := by
  obtain ⟨c, hc⟩ := X.exists_index_eq hX
  refine ⟨c, fun {P A D R} hP hR hA hAb hD => hc hP hA.isConnection hAb hA.integrable
    ⟨R + 1, fun x hx i => ?_⟩ hD⟩
  have h1 := hA.selfDualCurvature_add i x
  rwa [P.eq_zero i fun h => (lt_add_one R).not_ge (hx.trans (hR h)), add_zero] at h1

end TwistedSpace

end FurtherProofs.PropertyP
