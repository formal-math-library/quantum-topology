/-
The Spin^c classes partition the generators and no disks are counted across them.
-/
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# The partition of the generators by classes

Labels of all `Spin^c` classes partition the generators of a diagram with analytic data, and the
counts of disks vanish between different parts.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 4.1.

## Main results

* `FloerAnalysis.SpinClass.existsUnique_index_mem_spinGenerators`
* `FloerAnalysis.SpinClass.levelCount_eq_zero_of_notMem_spinGenerators`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **Labels of the classes label the generators**, each once. -/
theorem existsUnique_index_mem_spinGenerators {ι : Type*}
    {t : ι → Manifold.VectorFieldClass (𝓡 3) M} (ht : Bijective t) (x : D.Generator) :
    ∃! i, x ∈ D.spinGenerators (t i) := by
  obtain ⟨s, hs, huniq⟩ := existsUnique_mem_spinGenerators D x
  obtain ⟨i, rfl⟩ := ht.surjective s
  exact ⟨i, hs, fun j hj => ht.injective (huniq _ hj)⟩

/-- **No disk is counted out of a class.** -/
theorem levelCount_eq_zero_of_notMem_spinGenerators {x y : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hx : x ∈ D.spinGenerators s)
    (hy : y ∉ D.spinGenerators s) (J : D.StructurePath) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x : D.SymProduct) (y : D.SymProduct) n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero J
      (fun φ _ => hy ((mem_spinGenerators_iff_joined D hx).2 ⟨φ⟩)) _

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
