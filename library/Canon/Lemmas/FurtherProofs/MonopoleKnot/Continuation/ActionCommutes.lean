/-
The map `U` of a regular datum of monopole Floer theory is a chain map.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Differential
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Commutes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Functions

/-!
# The map `U` of a regular datum

The map `U` counts trajectories on which an equivariant function vanishes at time zero.  The signs
over the cylinder count these as `U` does, and so `U` commutes with the differential.

## Main result

* `FurtherProofs.MonopoleKnot.CountedDatum.commute_integralCut`
-/

open scoped ContDiff Manifold
open Module MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

open AdmissibleFloer InstantonKnot

/-- **The map `U`** commutes with the differential. -/
theorem CountedDatum.commute_integralCut (N : CountedDatum) {p : N.Slice}
    (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}) :
    Commute (mapOfMatrix fun a b : N.CriticalClass => integralCut N.orientation σ a b)
      N.differential := by
  obtain ⟨A⟩ := nonempty_phaseAtlas N.isLocalFrameOn
  obtain ⟨τ, f, g, hτ, hf, hg, h, h1⟩ := N.isRegular.exists_integralCut_eq N.orientation σ A
  have h2 := N.isCoherent_normalSigns.withParameter
  have h3 : -(-1) ^ finrank ℝ (Unit × ℝ) * productSign (ℂ × ℝ) ℝ = productSign (ℂ × ℝ) ℝ := by
    simp [finrank_zero_of_subsingleton]
  have h4 : (-1) ^ finrank ℝ (ℂ × ℝ) * productSign (ℂ × ℝ) ℝ = -productSign (ℂ × ℝ) ℝ := by
    simp [pow_succ]
  rw [h1]
  refine h.commute N.isRegular hτ hf hg (.of_mul_eq_one _ (frameSign_mul_self _))
    (N.hasOfficialCutSigns hτ hf hg h) h2.isInvariant
    (δ := fun | .inl _ => N.parity | .inr _ => N.parity)
    (.of_mul_eq_one _ (productSign_mul_self (V := ℂ × ℝ) (W := ℝ))) fun x k => ?_
  have h5 := N.isCount_normalSigns.hasLoss N.integralRigid_self
    N.isCoherent_normalSigns.isInvariant h2 (U := {l | 2 * l.2 ^ 2 - 1 < 0})
    (h.isRegularOver N.isRegular hτ hf hg (isOpen_lt (by fun_prop) continuous_const) (by norm_num)
      fun l hl => abs_le.1 ((sq_le_one_iff_abs_le_one l.2).1
        (by linarith [show 2 * l.2 ^ 2 - 1 < 0 from hl]))) x k
  rwa [h3, h4] at h5

end FurtherProofs.MonopoleKnot
