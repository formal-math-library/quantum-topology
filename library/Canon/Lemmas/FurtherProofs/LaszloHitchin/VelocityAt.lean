/-
The derivatives of the sections of moving vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Identifications

/-!
# The derivatives of the sections of moving vacua

The connection of the vacua moves a family of vacua by the operator of a vector field, up to a
number.  The derivative of the sections of such a family at a parameter depends on the section at
this parameter alone, up to the same number.

## Main definition

* `LaszloHitchin.IsVelocityAt`
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection LaszloRoute Module QuantumRep.SUn
open scoped ContDiff MatrixGroups

namespace LaszloHitchin

variable {g N : ℕ} {Q : QuantumModuli g N 0} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- At the parameter `y` the sections of the families of vacua `φ` that the operator of the series
`ℓ` moves in the direction `e`, up to a number `a`, have the derivative `s' + a s`, where `s` is the
section at `y`. -/
def IsVelocityAt (hN : 2 ≤ N) (h : T → SurfaceGroupExtension g →* SL(2, ℝ))
    (κ : T → Q.Total → List (RootFactor N) → ℂ) (e y : T) (ℓ : LaurentSeries ℂ) (k : ℕ+)
    (s s' : IrrTotal Q → ℂ) : Prop :=
  ∀ (U : Set T) (φ : T → Dual ℂ (vacuumModule hN k)) (F : T → IrrTotal Q → ℂ) (a : ℂ), IsOpen U →
    y ∈ U → (∀ z ∈ U, φ z ∈ vacuaFibre hN k (mirrorMarking (h z)) ∧
      IsSectionOf hN k (h z) (κ z) (φ z) (F z)) → (∀ u, ContDiffOn ℝ ∞ (fun z => φ z u) U) →
    F y = s → (∀ u, HasLineDerivAt ℝ (fun z => φ z u)
      (φ y (vectorFieldOperator hN k ℓ u) + a * φ y u) y e) →
        ∀ p, HasLineDerivAt ℝ (fun z => F z p) (s' p + a * s p) y e

end LaszloHitchin

end
