/-
Pairs of solutions on the halves of a neck modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SolutionPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Pairs of solutions modulo automorphisms

Solutions on a four-orbifold with a long neck are near pairs of solutions on its halves which have
the same limit on the neck.  An automorphism of the whole bundle gives automorphisms of the halves
which agree on the neck.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.orbitPairs`: such pairs modulo automorphisms.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} {K : SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  (W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε))
  (W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε'))
  (Q' : Family F' Unit) (Q'' : Family F'' Unit) (GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
  (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
  (G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))

/-- The pairs of regular solutions on the halves of a neck, modulo automorphisms, which have the
same limit on the neck and limits in the orbits `s` and `t` at the other ends. -/
def orbitPairs (s : ∀ k, (N k).Orbit (G k)) (t : ∀ k, (N' k).Orbit (G' k)) :
    Set (Quot (F'.AreSymmetric (W'.symmetries (Sum.rec (fun _ => GK) G))) ×
      Quot (F''.AreSymmetric (W''.symmetries (Sum.rec (fun _ => GK) G')))) :=
  {p | ∃ (x : ∀ k, (N k).CriticalClass) (y : ∀ k, (N' k).CriticalClass)
      (u : Fin 1 → K.CriticalClass) (A : L → FormSpace) (B : R → FormSpace),
    (∀ k, SliceDatum.orbit (G k) (x k) = s k) ∧ (∀ k, SliceDatum.orbit (G' k) (y k) = t k) ∧
      IsRegularPair W' W'' (Q'.problem fun _ _ => ()) (Q''.problem fun _ _ => ()) univ univ x y u
        (((), A), ((), B)) ∧ p = (Quot.mk _ A, Quot.mk _ B)}

end FurtherProofs.Orbifold.LongNeck
