/-
Symmetries of slices and of the bordisms between them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Datum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic

/-!
# Symmetries of bordisms

A free symmetry of a closed three-orbifold with data permutes the classes of critical connections.
An automorphism of the bundle of a bordism which does not depend on the time far out gives such
symmetries at all ends.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.AreClosed F U`: composites of the automorphisms `U`
  are among them.
* `FurtherProofs.Orbifold.SliceDatum.Symmetries N Γ`: free symmetries of the slice `N`.
* `FurtherProofs.Orbifold.SliceDatum.Symmetries.perm`: the classes which correspond.
* `FurtherProofs.Orbifold.Bordism.IsSymmetry X U u`: automorphisms of the bundle of a bordism.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsFreeSymmetry.isCritical_carry`: the critical connections
  which correspond.
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formMap_one_apply)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Composites of the automorphisms `U` are among them, up to gauge transformations. -/
def QuaternionBundle.AreClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
    {Γ : Type*} (F : QuaternionBundle T) (U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∀ g h, ∃ v ∈ F.gaugeGroup, (∀ x q, U g x (U h x q) = v x * q * (v x)⁻¹) ∨
    ∃ k, ∀ x q, U g x (U h x q) = v x * U k x q * (v x)⁻¹

variable {Γ : Type*}

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : SliceDatum J}

section

variable [J.Boundaryless] {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : N.bundle.IsTurn N.bundle u c}

/-- **The critical connections** which correspond under an automorphism which commutes with the
term. -/
theorem isCritical_carry_iff (hk : h.Keeps N.term.toFun) :
    N.term.IsCritical (h.carry B) ↔ N.term.IsCritical B := by
  rw [SliceTerm.IsCritical, SliceTerm.IsCritical, h.isConnection_carry]
  refine and_congr_right fun hB => forall₂_congr fun i x => ?_
  have h1 : N.bundle.curvature (h.carry B) (i + 1) (i + 2) x =
      (u x).symm (N.bundle.curvature B (i + 1) (i + 2) x) := by
    refine (h.isBundleMap.curvature_eq (x := x) (fun _ _ => one_mem _) trivial (hB.1.isDiffAt x)
      (i + 1) (i + 2)).trans ?_
    simp [Matrix.one_apply]
  rw [h1, hk B hB, formMap_one_apply, ← map_add, LinearIsometryEquiv.map_eq_zero_iff]

/-- **The critical connections** which correspond under a symmetry. -/
theorem IsFreeSymmetry.isCritical_carry (hs : N.IsFreeSymmetry h) :
    N.term.IsCritical (h.carry B) ↔ N.term.IsCritical B := isCritical_carry_iff hs.keeps

end

variable (N Γ) in
/-- Free symmetries of the slice `N`, one for each element of `Γ`. -/
structure Symmetries where
  /-- The automorphisms of the bundle. -/
  turn (g : Γ) : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The differences of the reference connections. -/
  shift (g : Γ) : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]
  isTurn (g : Γ) : N.bundle.IsTurn N.bundle (turn g) (shift g)
  isFreeSymmetry (g : Γ) : N.IsFreeSymmetry (isTurn g)

/-- The classes of critical connections which correspond. -/
def Symmetries.perm [J.Boundaryless] (u : N.Symmetries Γ) (g : Γ) : Equiv.Perm N.CriticalClass :=
  Quotient.congr
    ((u.isTurn g).carry.subtypeEquiv fun _ => (u.isFreeSymmetry g).isCritical_carry.symm)
    fun _ _ => (u.isTurn g).isGaugeEquivalent_carry.symm

end SliceDatum

namespace Bordism

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

/-- The automorphisms `U` of the bundle of the bordism `X` do not depend on the time far out on the
ends: there they are the symmetries `u` of the slices. -/
structure IsSymmetry (X : Bordism N N') (U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (u : ∀ e, (slice N N' e).Symmetries Γ) : Prop where
  exists_isBundleMap (g : Γ) : ∃ b, X.bundle.IsBundleMap X.bundle (.refl X.Space) (U g) 1 b
  exists_incoming (i : ι) : ∃ r, ∀ g, ∀ p : ℝ × (datum (N i)).Slice, p.1 < -r →
    U g (X.incoming i p) = (u (.inl i)).turn g p.2
  exists_outgoing (k : κ) : ∃ r, ∀ g, ∀ p : ℝ × (datum (N' k)).Slice, r < p.1 →
    U g (X.outgoing k p) = (u (.inr k)).turn g p.2

end Bordism

end FurtherProofs.Orbifold
