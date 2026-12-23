/-
Closed three-orbifolds with another bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism

/-!
# Slices with another bundle

A closed three-orbifold with a metric may have several bundles.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.withBundle N B P`: the slice `N` with the bundle `B` and the
  perturbation `P` for it.
-/

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}

/-- The slice `N` with the bundle `B` and the perturbation `P`. -/
abbrev withBundle (N : SliceDatum J) (B : QuaternionBundle N.frame) (P : SliceTerm B) :
    SliceDatum J :=
  { N with bundle := B, term := P }

end FurtherProofs.Orbifold.SliceDatum
