/-
Solutions over orbifolds with ends modulo automorphisms of the bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Group

/-!
# Orbits of solutions

A group of automorphisms of a bundle may keep the perturbation.  Then the solutions are counted
modulo these automorphisms.  Over an orbifold with ends the group may be given far out on the ends.
The limits of these solutions are orbits of generators.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup N G`: groups which act freely on the classes
  of critical connections.
* `FurtherProofs.Orbifold.SliceDatum.Orbit N G`: classes of critical connections modulo the
  automorphisms in `G`.
* `FurtherProofs.Orbifold.QuaternionBundle.orbitNumber 𝒰 P K σ`: **the number of solutions modulo
  automorphisms**, with signs.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.symmetries W G`: automorphisms whose slices far
  out on the end `k` are in `G k`.
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Coarsen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- The same equations, with more fields taken as equivalent: also those which `r` joins. -/
def Theory.coarsen (𝒯 : Theory T V D) (r : (M → V) → (M → V) → Prop) : Theory T V D :=
  { 𝒯 with
    IsGaugeEquivalent := Relation.EqvGen fun A B => 𝒯.IsGaugeEquivalent A B ∨ r A B
    equivalence := Relation.EqvGen.is_equivalence _ }

/-- The same problem, with more fields taken as equivalent. -/
def Problem.coarsen {𝒯 : Theory T V D} {Λ Φ : Type*} (P : Problem 𝒯 Λ Φ)
    (r : (M → V) → (M → V) → Prop) : Problem (𝒯.coarsen r) Λ Φ where
  metric := P.metric
  term := P.term
  condition := P.condition

end Coarsen

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable (N : SliceDatum J) (G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

/-- The automorphisms in `G` commute with the term of the slice `N`.  Modulo the gauge
transformations they act freely on the classes of critical connections. -/
structure IsSymmetryGroup : Prop where
  le_automorphisms : G ≤ N.bundle.automorphisms
  innerAutomorphisms_le : N.bundle.innerAutomorphisms ≤ G
  isFreeSymmetry {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : N.bundle.IsTurn N.bundle u c) : u ∈ G → N.IsFreeSymmetry h

/-- The classes of critical connections modulo the automorphisms in `G`. -/
def Orbit : Type _ :=
  Quot fun x y : N.CriticalClass => ∃ u ∈ G, ∃ c, ∃ h : N.bundle.IsTurn N.bundle u c,
    ∃ A B : {B // N.term.IsCritical B}, ⟦A⟧ = x ∧ ⟦B⟧ = y ∧ h.carry A.1 = B.1

variable {N} in
/-- The orbit of a class. -/
def orbit (x : N.CriticalClass) : N.Orbit G := Quot.mk _ x

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle

variable (𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

variable (F) in
/-- The metrics and terms for which the term commutes with the automorphisms in `𝒰`. -/
def commutingData : Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | ∀ U ∈ 𝒰, ∀ b, ∀ h : F.IsTurn F U b, h.Keeps z.2}

variable (F) in
/-- An automorphism in `𝒰` carries the connection `A` to `B`. -/
def AreSymmetric (A B : M → FormSpace) : Prop :=
  ∃ U ∈ 𝒰, ∃ b, ∃ h : F.IsTurn F U b, h.carry A = B

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **The number of solutions** in `K` modulo gauge transformations and the automorphisms in `𝒰`,
each with its sign `σ`. -/
def orbitNumber (P : Problem F.theory Λ Φ) (K : Set (Λ × (M → FormSpace)))
    (σ : Λ × (M → FormSpace) → ℤ) : ℤ :=
  (P.coarsen (F.AreSymmetric 𝒰)).count K σ

namespace Ends

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

/-- The automorphisms of the bundle whose slices far out on the end `k` are in `G k`. -/
def symmetries : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  carrier := {U | U ∈ F.automorphisms ∧ ∃ R, ∀ k t, R < ε k * t →
    (fun y => U ((W.endAt k).map (t, y))) ∈ G k}
  one_mem' := ⟨one_mem _, 0, fun k _ _ => one_mem (G k)⟩
  mul_mem' := fun ⟨hU, R, hR⟩ ⟨hV, R', hR'⟩ => ⟨mul_mem hU hV, max R R', fun k t ht =>
    mul_mem (hR k t ((le_max_left _ _).trans_lt ht)) (hR' k t ((le_max_right _ _).trans_lt ht))⟩
  inv_mem' := fun ⟨hU, R, hR⟩ => ⟨inv_mem hU, R, fun k t ht => inv_mem (hR k t ht)⟩

/-- The connections with limits in the orbits `s`. -/
def withOrbits (s : ∀ k, (N k).Orbit (G k)) : Set (M → FormSpace) :=
  {A | ∃ x, (∀ k, SliceDatum.orbit (G k) (x k) = s k) ∧ A ∈ W.withLimits x}

end Ends

end QuaternionBundle

end FurtherProofs.Orbifold
