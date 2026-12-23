/-
The parts of instanton homology for a relative grading modulo two.
-/
import Canon.InstantonFloer.Admissible.Complex
import Canon.Lemmas.InstantonFloer.Admissible.RelativeParity

/-!
# The parts of instanton homology for a relative grading

## Main definitions

* `InstantonFloer.Admissible.OrientationData.degreePart ε p`: the classes on the generators of
  degree `p` for any grading `ε`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} (d : OrientationData a)

/-- The classes in homology of the cycles on the generators which have the degree `p` for `ε`. -/
def degreePart (ε : a.CriticalClass → ZMod 2) (p : ZMod 2) : Submodule ℂ d.homology :=
  classesIn d.differential (Finsupp.supported ℂ ℂ {x | ε x = p})

end InstantonFloer.Admissible.OrientationData
