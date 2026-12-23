/-
Connections on the halves of a long neck with the same limits, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedConnection

/-!
# Matched connections over orbifolds

Connections on the two halves of a manifold with a long neck can be glued if they have the same
limits on the neck.  Two such pairs give the same connections on long necks if gauge transformations
of the halves carry one to the other and have the same limits on the neck.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAsymptotic W A B`: the connection `A` tends
  to the connections `B k` of the slices at the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreMatched W' W'' a b`: the connections `a`
  and `b` have the same limits on the neck.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsJointlyEquivalent W' W'' p q`: the pairs
  `p` and `q` give the same connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.neckSigns W' W''`: the signs at the necks which
  come from signs on the halves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [I₁.Boundaryless] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [I₂.Boundaryless] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The connection `A` tends to the connections `B k` of the slices at the ends. -/
def IsAsymptotic (W : F'.Ends N ε) (A : L → FormSpace)
    (B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop :=
  ∃ A₀ c, (∀ k t y, c < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (B k y)) ∧
    F'.IsAsymptotic W.time A₀ A

variable (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
  (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε'))

/-- The connections `a` and `b` on the halves have the same limits on the neck. -/
def AreMatched (a : L → FormSpace) (b : R → FormSpace) : Prop :=
  ∃ B B', W'.IsAsymptotic a B ∧ W''.IsAsymptotic b B' ∧ ∀ k, B (.inl k) = B' (.inl k)

/-- The gauge transformations `g` and `h` of the halves have the same limits on the neck. -/
def HaveSameLimits (g : L → ℍ[ℝ]) (h : R → ℍ[ℝ]) : Prop :=
  ∀ δ > 0, ∃ c, ∀ (k : η) (t t' : ℝ) (y : (K k).Slice), c < t → c < -t' →
    ‖g ((W'.endAt (.inl k)).map (t, y)) - h ((W''.endAt (.inl k)).map (t', y))‖ ≤ δ

/-- Gauge transformations with the same limits on the neck carry the pair `p` to the pair `q`. -/
def IsJointlyEquivalent (p q : (L → FormSpace) × (R → FormSpace)) : Prop :=
  ∃ g ∈ F'.gaugeGroup, ∃ h ∈ F''.gaugeGroup, W'.HaveSameLimits W'' g h ∧
    F'.gaugeTransform g p.1 = q.1 ∧ F''.gaugeTransform h p.2 = q.2

/-- The signs at the necks which are products of locally constant signs on the halves. -/
def neckSigns : Subgroup (η → ℤˣ) where
  carrier := {ζ | ∃ σ : L → ℤˣ, IsLocallyConstant σ ∧ ∃ τ : R → ℤˣ, IsLocallyConstant τ ∧
    ∀ k (t : ℝ) (y : (K k).Slice), 0 < t →
      ζ k = σ ((W'.endAt (.inl k)).map (t, y)) * τ ((W''.endAt (.inl k)).map (-t, y))}
  mul_mem' := by
    rintro ζ ζ' ⟨σ, hσ, τ, hτ, h⟩ ⟨σ', hσ', τ', hτ', h'⟩
    exact ⟨σ * σ', hσ.mul hσ', τ * τ', hτ.mul hτ', fun k t y ht => by
      rw [Pi.mul_apply, h k t y ht, h' k t y ht]
      exact mul_mul_mul_comm ..⟩
  one_mem' := ⟨1, .const 1, 1, .const 1, fun _ _ _ _ => (mul_one 1).symm⟩
  inv_mem' := by
    rintro ζ ⟨σ, hσ, τ, hτ, h⟩
    exact ⟨σ⁻¹, hσ.inv, τ⁻¹, hτ.inv, fun k t y ht => by
      rw [Pi.inv_apply, h k t y ht, mul_inv]
      rfl⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
