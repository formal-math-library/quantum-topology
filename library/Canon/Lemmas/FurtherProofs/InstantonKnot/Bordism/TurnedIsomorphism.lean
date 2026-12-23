/-
Isomorphisms of bordisms which are gauge transformations far out on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform

/-!
# Isomorphisms which turn the ends

An isomorphism of bordisms is the identity far out on the ends.  Here the isomorphism of the bundles
may be conjugation by a fixed gauge transformation of each closed three-manifold instead.

## Main definitions

* `FurtherProofs.InstantonKnot.Bordism.IsTurnedIsomorphism X X' j U`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The diffeomorphism `j` and the isomorphism `U` of the bundles are an isomorphism of bordisms
which is the identity on the ends far out, up to conjugation by gauge transformations of the closed
three-manifolds. -/
structure IsTurnedIsomorphism (X X' : Bordism N N') (j : OpenPartialHomeomorph X.Space X'.Space)
    (U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isPositive : X.frame.IsPositive X'.frame j
  map_mul (x : X.Space) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isCovered : X.bundle.IsCovered X'.bundle.toMetricBundle j U
  exists_incoming (i : ι) : ∃ g ∈ (N i).bundle.gaugeGroup, ∃ r, ∀ p : ℝ × (N i).Space, p.1 < -r →
    j (X.incoming i p) = X'.incoming i p ∧
      ∀ q, U (X.incoming i p) q = g p.2 * q * (g p.2)⁻¹
  exists_outgoing (k : κ) : ∃ g ∈ (N' k).bundle.gaugeGroup, ∃ r, ∀ p : ℝ × (N' k).Space, r < p.1 →
    j (X.outgoing k p) = X'.outgoing k p ∧
      ∀ q, U (X.outgoing k p) q = g p.2 * q * (g p.2)⁻¹

end FurtherProofs.InstantonKnot.Bordism
