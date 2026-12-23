/-
The degrees of the generators of the Poincaré sphere.
-/
import Canon.Lemmas.GaugeAnalysis.BinaryIcosahedralQuotient
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GaugeGrade
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift
import Canon.Lemmas.GaugeAnalysis.ClosedOrientationExample
import Canon.Lemmas.GaugeAnalysis.FiniteGroupClasses

/-!
# Degrees over the Poincaré sphere

The Poincaré sphere has finitely many generators, all non-degenerate, so a shift exists.  There is a
generator, so the part of the complex of its degree is not zero.

## Main results

* `GaugeAnalysis.InstantonClosed.hasDegree_single_mem`: a class with a degree lies in that part.
* `GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_degree`: the example.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis.InstantonClosed

open Manifold3 (SphereQuotient)

attribute [local instance]
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- The generator on a class of degree `j` lies in the chains of degree `j`. -/
theorem hasDegree_single_mem (d : OrientationData P π) {a : IrreducibleCriticalClass P π}
    {j : ZMod 8} (h : HasDegree a j) : Finsupp.single a (1 : ℤ) ∈ degreePart d j :=
  Finsupp.single_mem_supported ℤ 1 h

/-- **The Poincaré sphere has a non-zero chain group in some degree**: a shift exists, every
generator has exactly one degree, and there is a generator. -/
theorem exists_binaryIcosahedral_degree
    [MeasurableSpace (SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element,
        (∃ δ, IsShift (loopFreeFamily e) π δ) ∧
          (∀ a : IrreducibleCriticalClass (loopFreeFamily e) π, ∃! j, HasDegree a j) ∧
          ∃ (d : OrientationData (loopFreeFamily e) π) (j : ZMod 8), degreePart d j ≠ ⊥ := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  refine ⟨e, fun π => ?_⟩
  obtain ⟨x₀⟩ : Nonempty (SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  have := SphereQuotient.finite_fundamentalGroup Quaternion.binaryIcosahedral x₀
  have : Finite (IrreducibleCriticalClass (loopFreeFamily e) π) :=
    finite_irreducibleCriticalClass_of_flat x₀ fun A hA => by
      rw [criticalSet_loopFreeFamily, criticalSet_zero_eq_flat] at hA
      exact hA.2
  have hnd := fun A hA (_ : IsIrreducible e A) => (he π).2.1 A hA
  have hdeg := exists_hasDegree (loopFreeFamily e) π
  refine ⟨FarTopology.InstantonClosed.exists_isShift _ π hnd,
    fun a => (hdeg a).elim fun j hj => ⟨j, hj, fun i hi => ?_⟩, ?_⟩
  · obtain ⟨B, hB, hi'⟩ := hi.1
    exact hj.2 B hB i hi'
  obtain ⟨a⟩ := (he π).2.2
  obtain ⟨j, hj⟩ := hdeg a
  obtain ⟨d⟩ := nonempty_orientationData_of_nondegenerate (P := loopFreeFamily e) (π := π) hnd
  refine ⟨d, j, fun h => ?_⟩
  have hmem := hasDegree_single_mem d hj
  rw [h, Submodule.mem_bot, Finsupp.single_eq_zero] at hmem
  exact one_ne_zero hmem

end GaugeAnalysis.InstantonClosed

end
