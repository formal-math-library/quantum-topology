/-
Isomorphisms of bordisms over orbifolds which are gauge transformations far out on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform

/-!
# Isomorphisms over orbifolds which turn the ends

An isomorphism of bordisms is the identity far out on the ends.  Here the isomorphism of the bundles
may be conjugation by a fixed gauge transformation of each closed three-orbifold instead, at the
regular points.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.IsTurnedIsomorphism X X' j U`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.Orbifold.Bordism

open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

/-- The homeomorphism `j` of orbifolds and the isomorphism `U` of the bundles are an isomorphism of
bordisms which is the identity on the ends far out, up to conjugation by gauge transformations of
the closed three-orbifolds. -/
structure IsTurnedIsomorphism (X X' : Bordism N N') (j : OpenPartialHomeomorph X.Space X'.Space)
    (U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isPositive : X.frame.IsPositive X'.frame j
  map_mul (x : X.Space) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isCovered : X.bundle.IsCovered X'.bundle.toMetricBundle j U
  exists_incoming (i : ι) : ∃ g ∈ (datum (N i)).bundle.gaugeGroup, ∃ r,
    ∀ p : ℝ × (datum (N i)).Slice, p.1 < -r → j (X.incoming i p) = X'.incoming i p ∧
      (lift (X.incoming i p) ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space)) →
        ∀ q, U (X.incoming i p) q = g p.2 * q * (g p.2)⁻¹)
  exists_outgoing (k : κ) : ∃ g ∈ (datum (N' k)).bundle.gaugeGroup, ∃ r,
    ∀ p : ℝ × (datum (N' k)).Slice, r < p.1 → j (X.outgoing k p) = X'.outgoing k p ∧
      (lift (X.outgoing k p) ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space)) →
        ∀ q, U (X.outgoing k p) q = g p.2 * q * (g p.2)⁻¹)

end FurtherProofs.Orbifold.Bordism
