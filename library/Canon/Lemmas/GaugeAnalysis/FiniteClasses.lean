/-
Finitely many critical classes give finite-dimensional instanton homology.
-/
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.InstantonFloer.Webs.SharpWeb

/-!
# Finite-dimensionality of instanton homology

The complexes are free on the critical classes, so finitely many classes give finitely generated
homology.  Generalised eigenspaces of one operator for distinct eigenvalues are independent.

## Main results

* `GaugeAnalysis.moduleFinite_sharpHomology`: `J♯` is finite dimensional when the classes are finite.
* `GaugeAnalysis.finiteDimensional_suturedHomology`: so is sutured instanton homology.
* `GaugeAnalysis.iSupIndep_doubledEigenPart`: the parts for the eigenvalues `2 i` are independent.
-/

open scoped Manifold ContDiff
open InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace GaugeAnalysis

/-- The homology of a marked bifold with finitely many critical classes is finitely generated. -/
theorem moduleFinite_homology {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} (a : InstantonWeb.FloerData I S U w)
    [Finite a.CriticalClass] : Module.Finite (ZMod 2) a.homology :=
  inferInstanceAs (Module.Finite (ZMod 2) (a.cycles ⧸ a.boundaries))

/-- With finitely many critical classes the group `J♯` is finite dimensional. -/
theorem moduleFinite_sharpHomology {K : Web} (a : SharpData K) [Finite a.data.CriticalClass] :
    Module.Finite (ZMod 2) a.homology :=
  moduleFinite_homology a.data

section Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : InstantonFloer.Admissible.FloerData o w}

/-- The homology of an admissible bundle with finitely many critical classes is finite
dimensional. -/
theorem finiteDimensional_homology [Finite a.CriticalClass] (d : OrientationData a) :
    FiniteDimensional ℂ d.homology :=
  inferInstance

/-- With finitely many critical classes sutured instanton homology is finite dimensional. -/
theorem finiteDimensional_suturedHomology [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    [Finite a.CriticalClass] (d : OrientationData a) (R : FibreSurface I M) :
    FiniteDimensional ℂ ↥(d.suturedHomology R) :=
  inferInstance

/-- The parts of a subspace for the generalised eigenvalues `2 i` of one operator are
independent. -/
theorem iSupIndep_doubledEigenPart {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (T : V →ₗ[ℂ] V) : iSupIndep fun i => doubledEigenPart S T i :=
  ((Module.End.independent_maxGenEigenspace T).comp
    fun i j h => by simpa using h).mono fun _ => inf_le_right

end Admissible

end GaugeAnalysis
