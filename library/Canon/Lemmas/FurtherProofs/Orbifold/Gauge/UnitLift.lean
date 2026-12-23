/-
Lifts of bundles of quaternion algebras to the unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves

/-!
# Lifts to the unit quaternions

A bundle of quaternion algebras is given by its frames, which are conjugations by unit quaternions.
Over an open set it is lifted to a bundle of groups of unit quaternions by frames whose ratios are
continuous.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitFrame F O g`: frames.
* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitLift F V A p`: lifts.
* `FurtherProofs.Orbifold.QuaternionBundle.IsOddAt F A p x`: lifts which do not extend over `x`.
-/

open scoped Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {κ : Type*}

/-- Conjugation by the unit quaternions `g` is a smooth frame of the bundle over `O`. -/
def IsUnitFrame (F : QuaternionBundle T) (O : Set X) (g : X → ℍ[ℝ]) : Prop :=
  (∀ x, ‖g x‖ = 1) ∧ ∀ x ∈ O, ∀ q, F.IsSmoothAt (fun y => g y * q * (g y)⁻¹) x

/-- A lift of the bundle over the open set `V` to the unit quaternions: it has the frames `p k` over
the open sets `A k`, and their ratios are continuous. -/
structure IsUnitLift (F : QuaternionBundle T) (V : Set X) (A : κ → Set X) (p : κ → X → ℍ[ℝ]) :
    Prop where
  isOpen (k : κ) : IsOpen (A k)
  iUnion_eq : ⋃ k, A k = V
  isUnitFrame (k : κ) : F.IsUnitFrame (A k) (p k)
  continuousOn (k l : κ) : ContinuousOn (fun x => (p k x)⁻¹ * p l x) (A k ∩ A l)

/-- The lift with the frames `p k` over the sets `A k` does not extend over the point `x`. -/
def IsOddAt (F : QuaternionBundle T) (A : κ → Set X) (p : κ → X → ℍ[ℝ]) (x : X) : Prop :=
  ∀ O, IsOpen O → x ∈ O → ∀ g, F.IsUnitFrame O g →
    ∃ k, ¬ContinuousOn (fun y => (p k y)⁻¹ * g y) (A k ∩ O)

end FurtherProofs.Orbifold.QuaternionBundle
