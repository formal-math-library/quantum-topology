/-
Directions for terms with the same critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic

/-!
# Directions and critical connections

The directions along which a term is changed only depend on its critical connections.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsDirection.congr`
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S S' : SliceTerm F}

/-- Directions for terms with the same critical connections. -/
theorem IsDirection.congr {R : SliceTerm F} (hR : S.IsDirection R)
    (h : ∀ X, S'.IsCritical X ↔ S.IsCritical X) : S'.IsDirection R where
  isSmoothTerm := hR.isSmoothTerm
  exists_toFun_eq_zero := hR.exists_toFun_eq_zero.imp fun _ hr =>
    ⟨hr.1, fun X A hX => hr.2 X A ((h X).1 hX)⟩
  function_eq X Y hX hY := hR.function_eq X Y ((h X).1 hX) ((h Y).1 hY)

end FurtherProofs.Orbifold.SliceTerm
