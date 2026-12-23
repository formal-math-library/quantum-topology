/-
Variations of almost complex structures.
-/
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Tamed
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Variations of almost complex structures

For a compatible structure `J` the tamed structures are the inverse Cayley transforms of the fields
`W` of antilinear maps of norm less than one.  The equation `∂u/∂x + J' ∂u/∂y = 0` for the structure
of `W` is affine in `W`: `∂u/∂x + J ∂u/∂y = W (∂u/∂x - J ∂u/∂y)`.  In a generic family `W` runs
through the sums of countably many fields, with an absolutely summable sequence of coefficients.
A cylindrical structure stays cylindrical for symmetric fields of maps of the contact planes.

## Main definitions

* `KnotContact.vary J W`: the structure of the field `W`.
* `KnotContact.Parameters`, `KnotContact.combine μ t`: the sums.
* `KnotContact.IsContactVariation J W`: the fields that keep cylindrical structures.
* `KnotContact.IsVariationFamily J O μ`: countably many such fields, zero off `O`, whose sums
  contain all variations at the points of `O`.
-/

open Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact

/-- The structure with the Cayley transform `W` for `J`. -/
def vary (J W : Phase → Phase →L[ℝ] Phase) (x : Phase) : Phase →L[ℝ] Phase :=
  uncayley (J x) (W x)

/-- The absolutely summable sequences. -/
abbrev Parameters : Type :=
  lp (fun _ : ℕ => ℝ) 1

/-- The sum of the fields `μ i` with the coefficients `t i`. -/
def combine (μ : ℕ → Phase → Phase →L[ℝ] Phase) (t : Parameters) (x : Phase) :
    Phase →L[ℝ] Phase :=
  ∑' i, t i • μ i x

/-- A smooth field of symmetric maps of the contact planes, antilinear for `J`, of norm at most one
half, and invariant under translation in the symplectisation. -/
structure IsContactVariation (J W : Phase → Phase →L[ℝ] Phase) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ W {x | x.2 ≠ 0}
  apply_structure : ∀ x : Phase, x.2 ≠ 0 → ∀ v, W x (J x v) = -J x (W x v)
  apply_radial : ∀ x : Phase, x.2 ≠ 0 → W x (0, x.2) = 0
  mem_contact : ∀ x : Phase, x.2 ≠ 0 → ∀ v, W x v ∈ contactSpace x
  pairing_map : ∀ x : Phase, x.2 ≠ 0 → ∀ v w,
    liouvillePairing (W x v) w = -liouvillePairing v (W x w)
  pairing_le : ∀ x : Phase, x.2 ≠ 0 → ∀ v ∈ contactSpace x,
    4 * liouvillePairing (W x v) (J x (W x v)) ≤ liouvillePairing v (J x v)
  apply_scale : ∀ (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → ∀ v : Phase,
    W (scaleFibre c x) (scaleFibre c v) = scaleFibre c (W x v)

/-- Countably many variations of `J` with uniformly bounded derivatives, each zero near all points
off `O`.  At a point of `O` their sums contain a variation that takes a given value at a given vector
of the contact plane, cut off to any neighbourhood of the point. -/
structure IsVariationFamily (J : Phase → Phase →L[ℝ] Phase) (O : Set Phase)
    (μ : ℕ → Phase → Phase →L[ℝ] Phase) : Prop where
  isContactVariation : ∀ i, IsContactVariation J (μ i)
  eventually_eq_zero : ∀ i, ∀ x ∉ O, x.2 ≠ 0 → ∀ᶠ y in 𝓝 x, μ i y = 0
  bound : FloerAnalysis.HasUniformDerivBounds ⊤ μ {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}
  rich : ∀ x ∈ O, ∀ e ∈ contactSpace x, e ≠ 0 → ∀ v ∈ contactSpace x,
    ∃ ν : Phase → Phase →L[ℝ] Phase, ContinuousAt ν x ∧ ν x e = v ∧ ∀ V ∈ 𝓝 x,
      ∃ (β : Phase → ℝ) (t : Parameters), ContinuousOn β {y | y.2 ≠ 0} ∧ (∀ y, 0 ≤ β y) ∧
        0 < β x ∧ (∀ y : Phase, y.2 ≠ 0 → β y ≠ 0 → ∃ c > 0, scaleFibre c y ∈ V) ∧
        ∀ y : Phase, y.2 ≠ 0 → combine μ t y = β y • ν y

end KnotContact

end
