/-
Cylinders over three-orbifolds have even parity.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parity

/-!
# The parity of cylinders

The indices of the linearised equations on the cylinder over a slice have the parity of the sum of
the degrees of both limits.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsCylinder.hasParity`
-/

open scoped Manifold
open Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

namespace Bordism

variable {N : FloerSlice}

/-- The parity of the model equations. -/
private theorem exists_hasParity_cylinder [mM : MeasurableSpace (ℝ × N.datum.Slice)]
    [hM : BorelSpace (ℝ × N.datum.Slice)] :
    let W := QuaternionBundle.Ends.ofCobordism (K := N) (K' := N) N.datum.cylinder
    ∃ P : Family N.datum.bundle.cylinder Unit, P.IsCylindrical W ∧
      W.HasParity P fun y => N.degree (y (.inl ())) + N.degree (y (.inr ())) := by
  intro W
  have hW := QuaternionBundle.Ends.isReindexed_ofCobordism (K := N) (K' := N) N.datum.cylinder
  obtain rfl : mM = Prod.instMeasurableSpace := hM.measurable_eq.trans BorelSpace.measurable_eq.symm
  exact ⟨N.datum.family Unit, hW.isCylindrical (N.datum.isCylindrical_family Unit),
    N.hasParity_cylinder.of_withLimits fun y =>
      ⟨_, (hW.withLimits_eq (hW.heq_limits _)).subset, rfl⟩⟩

/-- **Cylinders** are even. -/
theorem IsCylinder.hasParity {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    (h : X.IsCylinder) : X.HasParity 0 := by
  have hN := N.isLocallyDouble.hasIndexStep
  obtain ⟨j, hj⟩ := h.exists_isIsomorphism hN
  refine hj.hasParity ?_
  obtain ⟨c, hc⟩ := (line N hN).exists_hasParity
  rcases isEmpty_or_nonempty N.Generator with h0 | ⟨⟨x⟩⟩
  · intro m Λ _ _ _ P hP y
    exact h0.elim (y (.inl ()))
  have hM : @BorelSpace (ℝ × N.datum.Slice) _ (borel _) := @BorelSpace.mk _ _ (borel _) rfl
  obtain ⟨P, h2, h4⟩ := @exists_hasParity_cylinder N (borel _) hM
  have h3 := hc (lineModel N hN) h2
  have h5 := congrFun (h3.eq h4 h2 h2 (Sum.rec (fun _ => N.isRegular) fun _ => N.isRegular))
    (limits (fun _ => x) fun _ => x)
  obtain rfl : c = 0 := by
    rw [Fintype.sum_sum_type] at h5
    simpa using h5
  exact hc

end Bordism

end FurtherProofs.Orbifold
