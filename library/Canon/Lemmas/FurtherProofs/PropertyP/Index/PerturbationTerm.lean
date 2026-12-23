/-
The derivative of a perturbation as an operator of order zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TestForms

/-!
# Derivatives of perturbations on square integrable forms

The derivative of a perturbation is bounded in terms of the values of forms in `L²`.  So it extends
from the forms of class `L²_1` to the square integrable ones, as an operator of order zero.

## Main definitions

* `FurtherProofs.PropertyP.perturbationTerm P hA hC ht hd J`: the extension.

## Main results

* `FurtherProofs.PropertyP.perturbationDeriv_eq_comp`: the derivative is given by the extension.
* `FurtherProofs.PropertyP.coeFn_perturbationTerm`: the values at smooth forms.
* `FurtherProofs.PropertyP.norm_perturbationTerm_le`: the norm.
-/

open scoped Manifold ContDiff NNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {C : ℝ≥0} {A : Fin 4 → M → ℍ[ℝ]} {w v : M → FormSpace}
  {J K : TwistedJets (twistForm q) imaginaryForms he}

variable (P : Perturbation (I := I) e q) (hA : IsConnection I q A) (hC : IsEmbedded he q C)
  (ht : IsTwist e q) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The derivative of a perturbation** at the form `J` as an operator on square integrable
forms. -/
def perturbationTerm (J : TwistedJets (twistForm q) imaginaryForms he) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  (perturbationDeriv P hA hC ht hd J).toLinearMap.extendOfNorm
    (twistedValue (twistForm q) imaginaryForms he).toLinearMap

variable [SigmaCompactSpace M] [T2Space M] [Fintype G]

/-- The derivative on forms of class `L²_1`. -/
theorem perturbationDeriv_eq_comp : perturbationDeriv P hA hC ht hd J =
    perturbationTerm P hA hC ht hd J ∘L twistedValue (twistForm q) imaginaryForms he :=
  ContinuousLinearMap.ext fun K => (LinearMap.extendOfNorm_eq
    (denseRange_twistedValue ht ht.isIsometricAction_twistForm)
      ⟨_, norm_perturbationDeriv_apply_le hA hC ht hd J⟩ K).symm

theorem norm_perturbationTerm_le :
    ‖perturbationTerm P hA hC ht hd J‖ ≤ 4 * P.majorant.bound :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_twistedValue ht ht.isIsometricAction_twistForm)
    (by positivity) (norm_perturbationDeriv_apply_le hA hC ht hd J)

/-- **The values at smooth forms.** -/
theorem coeFn_perturbationTerm (hJ : IsSmoothJet J w) (hK : IsSmoothJet K v) :
    (perturbationTerm P hA hC ht hd J (twistedValue _ _ he K)).1 =ᵐ[frameVolume e]
      variationDeriv P A w v := by
  have h := coeFn_perturbationDeriv (P := P) hA hC ht hd hJ hK
  rwa [perturbationDeriv_eq_comp] at h

/-- The values at smooth forms for the derivative at the connection. -/
theorem coeFn_perturbationTerm_zero (hK : IsSmoothJet K v) :
    (perturbationTerm P hA hC ht hd 0 (twistedValue _ _ he K)).1 =ᵐ[frameVolume e]
      selfDualForm (P.deriv A (components v)) := by
  have h := coeFn_perturbationTerm P hA hC ht hd (.zero _ _ he) hK
  rwa [variationDeriv, show A + components (0 : M → FormSpace) = A from add_zero A] at h

end FurtherProofs.PropertyP
