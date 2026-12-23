/-
Winding numbers along a closed curve with another angle.
-/
import Canon.Lemmas.Hennings.SignOrder.Turns
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange

/-!
# Closed curves with another angle turn alike

Two parametrisations of a circle in a surface which differ by an increasing change of the angle have
the same winding numbers.

## Main results

* `AdditionalLemmas.SignOrder.turnAlike_of_isAngleChange`: a change of the angle.
-/

open Set FurtherProofs.KuperbergFramed
open scoped Real

namespace AdditionalLemmas.SignOrder

/-- **A closed curve after a change of the angle turns like the old one.** -/
theorem turnAlike_of_isAngleChange {M : Type*} [TopologicalSpace M] {R : Set M} {c c' : Circle → M}
    {φ : ℝ → ℝ} (hφ : IsAngleChange φ) (hc : Continuous c) (hR : ∀ z, c z ∈ R)
    (hc' : Continuous c') (hR' : ∀ z, c' z ∈ R)
    (he : ∀ τ ∈ Ioo 0 (2 * π), c' (Circle.exp τ) = c (Circle.exp (φ τ))) : TurnAlike R c' c :=
  (TurnAlike.of_angle hc hR hc' hR' (fun _ hτ => (hφ.continuousAt hτ).continuousWithinAt)
    (hφ.tendsto_zero.mono_right nhdsWithin_le_nhds)
    (hφ.tendsto_two_pi.mono_right nhdsWithin_le_nhds) he).symm

end AdditionalLemmas.SignOrder
