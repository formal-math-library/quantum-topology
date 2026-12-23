/-
Spinors and Szegő kernels of rank two on a closed quotient of the half-plane.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Canon.QuantumRep.SUn.Teichmuller
import Mathlib.Analysis.Meromorphic.Order

/-!
# Szegő kernels

A group `Γ` acts on the half-plane through matrices `ι γ`, and `ρ` is a representation of it in
`SU(2)`.  A spinor is a holomorphic form of weight one with values in the flat bundle of `ρ`: a
function `s` with `s (γ z) = (c z + d) ρ(γ) s(z)`.  The Szegő kernel is a function of two variables
of weight one in both that has a simple pole with residue one on the diagonal.  It exists when
there are no spinors, and then it is unique.

## Main definitions

* `FurtherTheory.Faithful.IsSpinor`, `FurtherTheory.Faithful.IsSzegoKernel`;
* `FurtherTheory.Faithful.wedge`: the determinant of two vectors of the plane.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] (ι : Γ →* SL(2, ℝ))
  (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- The determinant of two vectors. -/
def wedge (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

/-- A spinor of the flat bundle of `ρ`: a holomorphic form of weight one with values in it. -/
structure IsSpinor (s : ℂ → Fin 2 → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ s upperHalfPlaneSet
  equivariant : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    s (moebius (ι γ) z) = automorphyFactor (ι γ) z • Matrix.mulVec (ρ γ).1 (s z)

/-- The Szegő kernel of the flat bundle of `ρ`: holomorphic in two points that are not translates of
each other, of weight one in both, with a simple pole of residue one on the diagonal; at
translates it is zero. -/
structure IsSzegoKernel (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  differentiableAt : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
    (∀ γ, moebius (ι γ) w ≠ z) → ∀ i j, DifferentiableAt ℂ (fun p : ℂ × ℂ => S p.1 p.2 i j) (z, w)
  pole : ∀ x ∈ upperHalfPlaneSet, ∃ B : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i j, ∀ᶠ p in 𝓝 (x, x), DifferentiableAt ℂ (fun p : ℂ × ℂ => B p.1 p.2 i j) p) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (x, x), p.1 ≠ p.2 → S p.1 p.2 = (p.1 - p.2)⁻¹ • 1 + B p.1 p.2
  left : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
    S (moebius (ι γ) z) w = automorphyFactor (ι γ) z • ((ρ γ).1 * S z w)
  right : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet,
    S z (moebius (ι γ) w) = automorphyFactor (ι γ) w • (S z w * star (ρ γ).1)
  orbit : ∀ γ, ∀ w ∈ upperHalfPlaneSet, S (moebius (ι γ) w) w = 0

end FurtherTheory.Faithful
