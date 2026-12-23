/-
The relative grading modulo two of the generators of the instanton homology of a bundle.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.InstantonFloer.Admissible.ConstantEnds

/-!
# The relative grading modulo two

The generators of the instanton homology of an admissible bundle have a relative grading modulo
eight by spectral flow.  Here its reduction modulo two is recorded, by the functions that have the
right differences.

## Main definitions

* `InstantonFloer.Admissible.OrientationData.HasParityDifference`: the differences of degree.
* `InstantonFloer.Admissible.OrientationData.IsParity`: the functions with these differences.
-/

open scoped Manifold ContDiff
open Set
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

namespace OrientationData

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} (d : OrientationData a)

/-- The class `p` modulo two is the difference of the degrees of the generators `y` and `x`: the
parity of the index of the linearised operator along some path of connections from the
representative of `x`, at all negative times, to a connection in the class `y`, at all times after
`1`. -/
def HasParityDifference (x y : a.CriticalClass) (p : ZMod 2) : Prop :=
  ∃ (B : ℝ → FrameOneForm a.atlas) (τ : FrameZeroForm a.atlas) (n : ℤ),
    (∀ t, (d.rep x).bundle.IsConnection (B t)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => B q.1 i q.2 μ) (univ ×ˢ a.atlas.domain i)) ∧
      IsConstantAtEnds B (d.rep x).form (B 1) ∧ d.IsEnd x y τ (B 1) ∧
        HasIndex a.metric a.perturbation (d.rep x).spin B n ∧ (n : ZMod 2) = p

/-- The function `ε` is a grading modulo two of the generators: its differences are the parities
of the spectral flows. -/
def IsParity (ε : a.CriticalClass → ZMod 2) : Prop :=
  ∀ x y p, d.HasParityDifference x y p → ε y - ε x = p

end OrientationData

end InstantonFloer.Admissible
