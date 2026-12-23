/-
Signs of linear equations on the cylinder whose limits change slowly or become complex linear.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBox
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs
import Canon.Lemmas.FloerApplications.Taubes.Systems.Weighted

/-!
# Signs of equations at an end

The linearised equation of a holomorphic curve tends to an equation on the cylinder at each end. We
replace this limit by another one: slowly, through nondegenerate loops, or by its complex linear
part. Each change is a system on the cylinder, which has a sign.

## Main definitions

* `FarFloer.Taubes.AreSlowSigns σ K A E`: the signs of slow changes.
* `FarFloer.Taubes.turningSystem`: the equation becomes complex linear.
* `FarFloer.Taubes.HasEndSign σ r A g s`: the sign of a framing of the operator of an end.
-/

open Complex EmbeddedContact Set
open FurtherProofs.InstantonKnot (BorderFunction)
open SingularInstanton (Border relSign)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- The functions are read at another time `t` and in a frame that turns. -/
def ValueBorder.turn (θ : ℝ) (u : ℝ → ℂ) (b : ValueBorder (ℝ × ℝ)) : ValueBorder (ℝ × ℝ) :=
  let f (g : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := conj (u p.2) * g (p.1, p.2 + θ)
  ⟨b.m, b.n, fun i => f (b.unknown i), fun i => f (b.equation i)⟩

/-- The functions as unknowns and equations for the products of functions with `exp (-G)`. -/
def ValueBorder.scale {D : Type*} (G : D → ℝ) (b : ValueBorder D) : ValueBorder D :=
  ⟨b.m, b.n, fun i z => Real.exp (-G z) * b.unknown i z, fun i z => Real.exp (G z) * b.equation i z⟩

/-- The system on the cylinder whose term is `A` on the side `τ`. On the other side it is the
complex linear part of `A`, where `δ c` is subtracted. It changes where `τ c s` is between zero and
one. -/
def turningSystem (c δ : ℝ) (τ : ℤˣ) (A : ℝ → ℂ →L[ℝ] ℂ) (b : ValueBorder (ℝ × ℝ)) :
    CylinderSystem :=
  let D (t : ℝ) : ℂ →L[ℝ] ℂ := A t - complexPart (A t) + (δ * c) • .id ℝ ℂ
  ⟨fun p => A p.2 - Real.smoothTransition (1 - τ * (c * p.1)) • D p.2,
    fun σ t => if σ = τ then A t else A t - D t, b⟩

/-- A border for functions on the cylinder, for functions that are read at another time `t` and in a
frame that turns. -/
def turnedBorder (θ : ℝ) (u : ℝ → ℂ) (g : Border CylinderField CylinderField) :
    Border CylinderField CylinderField :=
  ⟨g.m, g.n, fun i s t => conj (u t) * g.ψ i s (t + θ),
    fun f => g.Q fun s t => u (t - θ) * f s (t - θ), g.M⟩

variable (σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare)

/-- Slow changes between the loops `A x` are regular without further unknowns and equations, and
their signs are quotients of the signs `E`. -/
def AreSlowSigns {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set V)
    (A : V → ℝ → ℂ →L[ℝ] ℂ) (E : V → ℤ) : Prop :=
  (∀ x ∈ K, E x * E x = 1) ∧ ∃ c > 0, ∀ (ψ : ℝ → V) (L : ℤˣ → V), ContDiff ℝ ∞ ψ →
    (∀ s, ψ s ∈ K ∧ ‖deriv ψ s‖ ≤ c) → (∃ R : ℝ, ∀ (σ : ℤˣ) (s : ℝ), R ≤ σ * s → ψ s = L σ) →
      let ℓ : CylinderSystem :=
        ⟨fun p => A (ψ p.1) p.2, fun σ => A (L σ), 0, 0, Fin.elim0, Fin.elim0⟩
      ℓ.IsRegular ∧ ℓ.signBy σ₀ = E (L 1) * E (L (-1))

/-- The framing `g` of the operator of an end with the potential `A` has the sign `s`, if functions
are measured after the product with `exp (r s)`. -/
def HasEndSign (r : ℝ) (A : ℝ → ℂ →L[ℝ] ℂ) (g : Border CylinderField CylinderField) (s : ℤ) :
    Prop :=
  let S := switchedPotential A fun t => complexPart (A t)
  ∃ b : ValueBorder (ℝ × ℝ), b.IsTest ∧
    let ℓ : CylinderSystem := ⟨fun q => S q.1 q.2 - r • .id ℝ ℂ,
      fun τ t => (if τ = 1 then A t else complexPart (A t)) - r • .id ℝ ℂ, b⟩
    ℓ.IsRegular ∧ relSign (cylinderOperator S) cylinderFields cylinderFields univ g
      (b.weightedCylinder r) * ℓ.signBy σ₀ = s

end FarFloer.Taubes
