/-
The fixed point of the gluing map from short curves and their propagation.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupFixedPoint
import Canon.Lemmas.Kleinian.Gluing.SetupPoints

/-!
# The contraction on a setting

With the differentials, the operator of series and the points of a setting, the contraction asks
only for lengths of curves with boundedly many short ones, a short curve near typical points and
the propagation of short curves one step up.

## Main results

* `Kleinian.Gluing.Setup.existsUnique_isFixedPt_of_short_of_join`: the fixed point.
-/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane
open Kleinian.Teichmueller

namespace Kleinian.Gluing.Setup

variable {I J : Type*} [Fintype I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {S : Setup I J} [∀ i, Countable (S.frame i).group]

attribute [local instance] Deformation.countable_deformedGroup

/-- **The fixed point from short curves and their propagation.** -/
theorem existsUnique_isFixedPt_of_short_of_join (hS : S.IsValid)
    (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
    (hdisc : ∀ i, DiscreteTopology (S.frame i).group)
    {C : Type*} {ℓ : (∀ i, Space (S.frame i)) → C → ℝ}
    {near : (∀ i, Space (S.frame i)) → ℝ → J × ℍ → C → Prop} {joined : C → C → Prop}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {N : ℕ}
    (hℓ : ∀ w w' c, ℓ w' c ≤ Real.exp (2 * dist w w') * ℓ w c)
    (hfin : ∀ w, ∃ T : Finset C, T.card ≤ N ∧ ∀ c, ℓ w c < ε₀ → c ∈ T)
    (hshort : ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ ε > 0, ∃ R : ℝ, ∃ η > 0, ∀ w,
      ∀ φ : Differentials hS hQ hdisc (gluingMap hS w),
      dist w (gluingMap hS w) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖gluingOperator w φ‖ < η →
      ∃ B, pointMass hS hQ hdisc (gluingMap hS w) φ B ≤ ENNReal.ofReal κ ∧
        ∀ q ∉ B, ∃ c, ℓ w c < ε ∧ near w R (pointDescent hS hQ hdisc w q) c)
    (hjoin : ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ R : ℝ, ∃ ε' > 0, ∃ η > 0, ∀ w,
      ∀ φ : Differentials hS hQ hdisc (gluingMap hS w),
      dist w (gluingMap hS w) ≤ D → ‖φ‖ ≤ 1 → ‖φ‖ - ‖gluingOperator w φ‖ < η →
      ∃ B, pointMass hS hQ hdisc (gluingMap hS w) φ B ≤ ENNReal.ofReal κ ∧
        ∀ q ∉ B, ∀ c, ℓ w c < ε' → near w R (pointDescent hS hQ hdisc w q) c →
          ∃ c', joined c c' ∧ ℓ (gluingMap hS w) c' ≤ ℓ w c ∧ near (gluingMap hS w) R q c')
    (hacyclic : ∀ c, ¬ Relation.TransGen joined c c) :
    ∃! w, IsFixedPt (gluingMap hS) w :=
  existsUnique_isFixedPt_gluingMap hS
    (Q := Differentials hS hQ hdisc) (θ := gluingOperator)
    (fun _ v φ => pairing v φ) (Pt := fun _ => J × ℍ) (pointMass hS hQ hdisc)
    (pointDescent hS hQ hdisc) (fun _ φ => norm_gluingOperator_le φ)
    (ofReal_norm_le_pointMass hS hQ hdisc) (pointMass_preimage_pointDescent_le hS hQ hdisc)
    hε₀ hℓ hfin hshort hjoin hacyclic (fun _ v φ => norm_pairing_le v φ)
    (fun _ v φ => pairing_gluingCoefficient v φ)
    (fun w _ hη => eventually_dist_param_le_pairing w hη)

end Kleinian.Gluing.Setup
