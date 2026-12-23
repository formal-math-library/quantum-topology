/-
Connections without parallel sections.
-/
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Connections without parallel sections

## Main definitions

* `FurtherProofs.InstantonKnot.HasNoParallel P B`: the connection `B` of the bundle `P` has no
  parallel section but zero.
-/

open scoped Manifold
open InstantonWeb

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The connection has no parallel section but zero. -/
def HasNoParallel (P : BifoldBundle A) (B : FrameOneForm A) : Prop :=
  ∀ γ, P.IsZeroForm γ → (∀ i, ∀ x ∈ A.domain i, ∀ μ, covDeriv B γ i x μ = 0) → γ = 0

end FurtherProofs.InstantonKnot
