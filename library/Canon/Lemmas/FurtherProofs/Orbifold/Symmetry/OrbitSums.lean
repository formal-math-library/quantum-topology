/-
Sums over the limits of connections on an orbifold with ends modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits
import Mathlib.GroupTheory.Index

/-!
# Sums over limits modulo automorphisms

An automorphism of the bundle over an orbifold with ends carries connections with given limits to
connections with others.  The number of solutions modulo automorphisms is a sum over the classes of
limits which correspond.  Some automorphisms move no limits, as they are gauge transformations far
out on the ends.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.Carries h x y`: an automorphism of a slice carries the class
  `x` to the class `y`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.limitSetoid W G`: limits which correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.orbitSum W G f s`: **the sum of a function of the
  limits** modulo automorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hiddenOrder W`: the number of automorphisms which
  move no limits.
-/

open scoped Manifold Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- The automorphism `u` carries a connection in the class `x` to one in the class `y`. -/
def SliceDatum.Carries {N : SliceDatum J} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle u c)
    (x y : N.CriticalClass) : Prop :=
  ∃ A B : {B // N.term.IsCritical B}, ⟦A⟧ = x ∧ ⟦B⟧ = y ∧ h.carry A.1 = B.1

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- The number of automorphisms, modulo gauge transformations, which are gauge transformations far
out on the ends. -/
def hiddenOrder : ℕ :=
  F.innerAutomorphisms.relIndex (W.symmetries fun k => (N k).bundle.innerAutomorphisms)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

/-- Limits of connections which correspond under an automorphism in `W.symmetries G`. -/
def limitSetoid : Setoid (∀ k, (N k).CriticalClass) :=
  Relation.EqvGen.setoid fun x y => ∃ A ∈ W.withLimits x, ∃ B ∈ W.withLimits y,
    F.AreSymmetric (W.symmetries G) A B

open Classical in
/-- The sum of the function `f` over the limits in the orbits `s`, one from each class modulo the
automorphisms in `W.symmetries G`. -/
def orbitSum {R : Type*} [AddCommMonoid R] (f : (∀ k, (N k).CriticalClass) → R)
    (s : ∀ k, (N k).Orbit (G k)) : R :=
  ∑ᶠ o : Quotient (W.limitSetoid G),
    if ∀ k, SliceDatum.orbit (G k) (o.out k) = s k then f o.out else 0

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
