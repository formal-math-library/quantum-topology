/-
Cheeger–Chern–Simons values of the flat connections of a boundary-unipotent representation.
-/
import Canon.Gauge.CheegerChernSimons
import Canon.Gauge.HolonomyRepresentation
import Canon.Ptolemy.BoundaryUnipotent

/-!
# Values of the flat connections of a representation

A boundary-unipotent representation of the fundamental group of a compact three-manifold is the
holonomy of flat connections on the trivial bundle whose restrictions to the boundary have strictly
upper triangular values. Their Cheeger–Chern–Simons value is the invariant of the representation.

## Main definition

* `Gauge.IsFlatConnectionValue o ρ v`: the class `v` is the value of such a connection.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}

/-- The representation `ρ` is boundary-unipotent, and the class `v` is the Cheeger–Chern–Simons
value of a flat connection on the trivial bundle that has a holonomy representation conjugate to
`ρ` and strictly upper triangular values on the boundary. -/
def IsFlatConnectionValue (o : Manifold.Orientation (𝓡∂ 3) M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ)
    (v : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) : Prop :=
  FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ ∧
  ∃ (A : Connection (𝓡∂ 3) M
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ)))
    (σ : FundamentalGroup M x₀ →*
      MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ))
    (P : Matrix.SpecialLinearGroup (Fin n) ℂ),
    A.IsFlat ∧ FurtherTheory.HasBoundaryValuesIn A (FurtherTheory.strictlyUpperTriangular n) ∧
      A.HasHolonomy x₀ σ ∧
      (∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑(P * ρ p * P⁻¹)) ∧
      cheegerChernSimons o A = v

end Gauge

end
