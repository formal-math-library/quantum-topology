/-
Connections over the cylinder of an orbifold which tend to non-degenerate connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Critical

/-!
# Connections with non-degenerate ends over orbifolds

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.HasNondegenerateEnds S A`: the connection `A` over the
  cylinder has bounded derivatives and tends to non-degenerate connections at both ends.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold
open FurtherProofs.InstantonKnot (headForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The connection `A` over the cylinder has bounded derivatives of all orders and tends to
non-degenerate connections at both ends. -/
structure SliceTerm.HasNondegenerateEnds [I.Boundaryless] (S : SliceTerm F)
    (A : ℝ × N → FormSpace) : Prop where
  isConnection : F.cylinder.IsConnection A
  orderSize_le (m : ℕ) : ∃ K : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m A p ≤ K
  exists_end (σ : ℝ) : |σ| = 1 → ∃ (X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hX : F.IsConnection X),
    (∀ v, S.hessian hX v = 0 → v = 0) ∧
      ∀ η > 0, ∃ R, ∀ p : ℝ × N, R < σ * p.1 → ‖A p - headForm 3 ℍ[ℝ] (X p.2)‖ ≤ η

end FurtherProofs.Orbifold
