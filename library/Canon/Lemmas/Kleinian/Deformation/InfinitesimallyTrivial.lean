/-
The kernel of the first variation on an invariant open set.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.Theta
import Canon.Lemmas.MeasurableRiemannMapping.Variation.Limit

/-!
# The kernel of the first variation

At a point outside an open set `U` that omits `0` and `1` the kernel of the first variation of the
normalised solution is holomorphic on `U`.

## Main results

* `Kleinian.Deformation.differentiableOn_variationKernel`: the kernel is holomorphic.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate
open MeasurableRiemann Kleinian.PoincareSeries

noncomputable section

namespace Kleinian.Deformation

variable {Γ : Type*} [Group Γ] {T : Γ → ℂ → ℂ} {U F : Set ℂ} {z : ℂ}

/-- The kernel of the first variation is holomorphic off its poles. -/
theorem differentiableOn_variationKernel (h0 : (0 : ℂ) ∉ U) (h1 : (1 : ℂ) ∉ U) (hz : z ∉ U) :
    DifferentiableOn ℂ (variationKernel z) U := fun x hx => by
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  have hx1 : x - 1 ≠ 0 := fun h => h1 (sub_eq_zero.1 h ▸ hx)
  have hxz : x - z ≠ 0 := fun h => hz (sub_eq_zero.1 h ▸ hx)
  have hd : DifferentiableAt ℂ (fun y => y * (y - 1) * (y - z)) x := by fun_prop
  have hk : DifferentiableAt ℂ (fun y => z * (z - 1) / (y * (y - 1) * (y - z))) x :=
    (differentiableAt_const (z * (z - 1))).div hd (mul_ne_zero (mul_ne_zero hx0 hx1) hxz)
  have hK : DifferentiableAt ℂ (variationKernel z) x := hk.const_mul (-(Real.pi : ℂ)⁻¹)
  exact hK.differentiableWithinAt

variable [Countable Γ]

end Kleinian.Deformation
