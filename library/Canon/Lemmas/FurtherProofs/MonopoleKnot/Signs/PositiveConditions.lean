/-
Conditions which are positive on the velocity of a trajectory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EqualBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.VelocityCondition

/-!
# Positive conditions

The linearised monopole equations along a trajectory of index one become an isomorphism with any
condition on the variations that is positive on the velocity.  Its sign does not depend on the
condition.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_withForms_of_pos`: the isomorphism.
* `FurtherProofs.MonopoleKnot.SliceDatum.withForms_eq_velocityOperator`: its sign.
-/

open MonopoleFloer FurtherProofs.InstantonKnot
open MeasureTheory (Lp)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {t : ℝ} (hD : D.HasRegularLines)
  (hx : D.IsGenerator x) (hy : D.IsGenerator y) (h1 : D.flow x y = 1) (ht : timeDeriv 1 z t ≠ 0)
  {K : D.spinc.pairs.jets} (hK : D.spinc.pairs.IsJet K.1 (D.pathEquiv (0, timeDeriv 1 z)))
  {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ} (hℓ : 0 < ℓ K 0)

include hz hD hx hy h1 ht hK hℓ

/-- **The linearised equations with a condition that is positive on the velocity** are an
isomorphism along a trajectory of index one. -/
theorem isInvertible_withForms_of_pos :
    (withForms (D.operator (D.pathEquiv (0, z))) ℓ).IsInvertible := by
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  have hm : ∃ s, z s ≠ z 0 := by
    by_contra! hm
    refine ht ?_
    rw [funext hm, timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
  refine InstantonKnot.isInvertible_withForms (Z := Unit)
    (L := fun _ => D.operator (D.pathEquiv (0, z))) (ℓ := fun _ => ℓ) continuous_const
    (fun _ => (isFredholm_operator hx' hy' (isAsymptotic_flowLine hz hx' hy')).1) (n := 0)
    (isInvertible_velocityOperator hz hD hx hy h1 ht) (z₀ := ()) rfl (fun _ J hJ h0 => ?_) ()
  obtain ⟨c, rfl⟩ := (operator_eq_zero_iff hz hx hy hD h1 hm hK).1 hJ
  rw [map_smul] at h0
  rw [(smul_eq_zero.1 h0).resolve_right fun h => hℓ.ne' (congrFun h 0), zero_smul]

/-- **The sign** of the linearised equations with a condition that is positive on the velocity is
that for the product with the velocity at one time. -/
theorem withForms_eq_velocityOperator
    {𝒟 : Set (D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume)}
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hσ : Orients 𝒟 σ) (h𝒟 : D.operator (D.pathEquiv (0, z)) ∈ 𝒟) :
    σ (withForms (D.operator (D.pathEquiv (0, z))) ℓ) = σ (D.velocityOperator hz.smooth t) := by
  have h0 := operator_timeDeriv hz (hD.isNondegenerate hx.1) (hD.isNondegenerate hy.1) hK
  refine hσ.eq_of_corner_eq (isInvertible_velocityOperator hz hD hx hy h1 ht)
    (isInvertible_withForms_of_pos hz hD hx hy h1 ht hK hℓ) rfl h𝒟
    (fun _ _ _ _ _ => Subsingleton.elim _ _) (x := fun _ => K) (fun _ => h0) ?_ ?_
  · rw [Matrix.det_fin_one]
    exact velocityForm_atTime_pos hz.smooth ht hK 0
  · rw [Matrix.det_fin_one]
    exact hℓ

end FurtherProofs.MonopoleKnot.SliceDatum

end
