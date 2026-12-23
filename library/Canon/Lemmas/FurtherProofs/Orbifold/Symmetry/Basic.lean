/-
Automorphisms of bundles over orbifolds with ends which keep the data.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Transfer

/-!
# Symmetries of the data over orbifolds

An automorphism of the bundle over a closed three-orbifold may commute with a perturbation.  It need
not be a gauge transformation.  It is free if it only keeps the classes of critical connections when
it is one.  Automorphisms of a bundle over an orbifold with ends give such symmetries of the slices
if they do not depend on the time far out.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.Keeps h τ`: the map `τ` of one-forms commutes
  with the automorphism.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.IsInner h`: gauge transformations.
* `FurtherProofs.Orbifold.SliceDatum.IsFreeSymmetry N h`: free symmetries of a slice.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry W U hu R`: automorphisms which do not
  depend on the time after the time `R`.
* `FurtherProofs.Orbifold.QuaternionBundle.keptData h`: metrics and perturbations which commute
  with automorphisms.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The map `τ` of one-forms commutes with the automorphism `U` on the connections. -/
def QuaternionBundle.IsTurn.Keeps (h : F.IsTurn F U b) (τ : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →
    M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∀ A, F.IsConnection A → ∀ x,
    τ (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (τ A x)

/-- The automorphism `U` is a gauge transformation. -/
def QuaternionBundle.IsTurn.IsInner (_ : F.IsTurn F U b) : Prop :=
  ∃ v ∈ F.gaugeGroup, ∀ x q, (U x).symm q = (v x)⁻¹ * q * v x

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- The term of the slice `N` commutes with the automorphism `u` of its bundle.  If `u` keeps the
class of a critical connection then it is a gauge transformation. -/
structure SliceDatum.IsFreeSymmetry (N : SliceDatum J) {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle u c) : Prop where
  keeps : h.Keeps N.term.toFun
  isInner {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : N.term.IsCritical B →
    N.bundle.IsGaugeEquivalent (h.carry B) B → h.IsInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ Γ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {u : Γ → ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : Γ → ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The automorphisms `U` of the bundle over an orbifold with ends do not depend on the time after
the time `R`: there they are the automorphisms `u` of the slices, which are free symmetries. -/
structure QuaternionBundle.Ends.IsSymmetry (W : F.Ends N ε) (U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hu : ∀ g k, (N k).bundle.IsTurn (N k).bundle (u g k) (c g k)) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  apply_map (g : Γ) (k : κ) {p : ℝ × (N k).Slice} : R < ε k * p.1 →
    U g ((W.endAt k).map p) = u g k p.2
  isFreeSymmetry (g : Γ) (k : κ) : (N k).IsFreeSymmetry (hu g k)

/-- The metrics and terms for which the term commutes with the automorphisms. -/
def QuaternionBundle.keptData {b : Γ → M → FormSpace} (h : ∀ g, F.IsTurn F (U g) (b g)) :
    Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | ∀ g, (h g).Keeps z.2}

end FurtherProofs.Orbifold
