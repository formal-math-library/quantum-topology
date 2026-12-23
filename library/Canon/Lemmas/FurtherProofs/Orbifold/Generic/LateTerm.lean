/-
Perturbations over orbifolds which begin late on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateFamily

/-!
# Perturbations which begin late on the ends

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLateTerm W Q R`: the perturbation `Q` begins
  after the time `R` on the ends.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The perturbation `Q` begins after the time `R` on the ends `W`.  There it only depends on the
slices, and from some time on it is that of the slices. -/
structure QuaternionBundle.Ends.IsLateTerm (W : F.Ends N ε) (Q : Perturbation F) (R : ℝ) :
    Prop where
  le_time : ∀ x ∈ Q.support, R ≤ W.time x
  isLocalOver : Q.IsLocalOver W.time
  isLate : W.IsLate Q.toFun R
  exists_isSliceTermAfter : ∃ R', ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R'

end FurtherProofs.Orbifold
