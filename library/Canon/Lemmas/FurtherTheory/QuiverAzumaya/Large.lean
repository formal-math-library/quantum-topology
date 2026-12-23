/-
Lower bounds for the dimensions of representations of quantised quiver algebras.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Triangular
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equations
import Canon.QuantumGroup.QuantumQuiver.MomentMap

/-!
# Representations over the big cell are large

At a primitive root of unity of odd order `ℓ` the nonzero finite-dimensional representations of
`D_q(Mat(Q, d))°` whose moment matrices have invertible lower right corner blocks have dimension at
least `ℓ ^ (Σ_e d_s d_t)`.  This is the property to be proved by induction over the arrows.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {k : Type} [Field k] (ℓ : ℕ) (q : kˣ)

/-- The nonzero finite-dimensional representations of the algebra of a quiver whose moment matrices
have invertible corner blocks have dimension at least `ℓ ^ (Σ_e d_s d_t)`. -/
def HasLargeModules (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    [Fintype Q.I₁] (d : Q.I₀ → ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]
    (G : Q.MatrixFamily d (Module.End k W))
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) (Module.End k W))
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) (Module.End k W)),
    IsLocalizedFamily q G Gs Gt →
    (∀ v, HasCorners (momentProduct ((q : k) - ↑q⁻¹) G Gs Gt v)) →
      ℓ ^ (∑ e, d (Q.s e) * d (Q.t e)) ≤ Module.finrank k W

/-- The same for one arrow between different vertices of dimensions `N` and `M`. -/
def HasLargeEdges (N M : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]
    (X : Matrix (Fin N) (Fin M) (Module.End k W)) (D : Matrix (Fin M) (Fin N) (Module.End k W))
    (F : Matrix (Fin N) (Fin N) (Module.End k W)),
    IsEdgePair q X D → (1 + ((q : k) - ↑q⁻¹) • (X * D)) * F = 1 →
    F * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1 → HasCorners F →
    HasCorners (1 + ((q : k) - ↑q⁻¹) • (D * X)) → ℓ ^ (N * M) ≤ Module.finrank k W

/-- The same for a loop at a vertex of dimension `N`. -/
def HasLargeLoops (N : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W]
    (A D A' D' : Matrix (Fin N) (Fin N) (Module.End k W)),
    IsLoopPair q A D → A * A' = 1 → A' * A = 1 → D * D' = 1 → D' * D = 1 →
    HasCorners (D * A' * D' * A) → ℓ ^ (N * N) ≤ Module.finrank k W

end FurtherTheory.QuiverAzumaya

end
