/-
The index of the linearised equation at connections which are trivial far out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TrivialFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SpaceIndex

/-!
# The index at connections which are trivial far out

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_index_trivial_eq`: the index is twice the charge,
  up to a constant of the space.
* `FurtherProofs.PropertyP.IsTrivialFarOut.inClass_of_index_eq`: on a connected twisted space the
  index determines the class.
-/

open scoped Manifold Quaternion
open Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {A B : Fin 4 → X → ℍ[ℝ]}
  {D D' : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
    TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)}

/-- **The index** at connections which are trivial far out. -/
theorem TwistedSpace.exists_index_trivial_eq (hX : 0 < X.card) : ∃ c : ℝ, ∀ {A D},
    IsTrivialFarOut X A → IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A D →
        (D.toLinearMap.index : ℝ) = c + 2 * charge X.isLocalFrameOn A := by
  obtain ⟨c, hc⟩ := X.exists_index_eq hX
  refine ⟨c, fun {A D} hA hD => ?_⟩
  obtain ⟨R, hR⟩ := hA.exists_energyDensity_eq_zero
  refine (hc Perturbation.hasCompactDomain_zero hA.isConnection hA.exists_norm_le
    hA.integrable_energyDensity ⟨R + 1, fun x hx i => ?_⟩ hD).2
  have h1 := norm_selfDualCurvature_le X.isLocalFrameOn A i x
  rw [hR x (by linarith), Real.sqrt_zero, mul_zero] at h1
  exact norm_le_zero_iff.1 h1

/-- **Connections which are trivial far out and have the same index are in one class.** -/
theorem IsTrivialFarOut.inClass_of_index_eq (hA : IsTrivialFarOut X A) (hX : X.IsConnected)
    (hB : IsTrivialFarOut X B)
    (hD : IsLinearization X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A D)
    (hD' : IsLinearization X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) B D')
    (h : D.toLinearMap.index = D'.toLinearMap.index) : InClass X.frame pairTwist B A := by
  obtain ⟨c, hc⟩ := TwistedSpace.exists_index_trivial_eq hX.1
  refine hA.inClass hX hB ?_
  linarith [hc hA hD, hc hB hD', congrArg (Int.cast : ℤ → ℝ) h]

end FurtherProofs.PropertyP
