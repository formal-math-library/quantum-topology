/-
Lemmas of `ClassPartition`, with lighter imports.
-/
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses

/-!
# The partition of the generators by classes

The lemmas of `FloerAnalysis.SpinClass.Proofs.ClassPartition`
that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.SpinClass.levelCount_eq_zero_of_notMem_spinGenerators'`
-/

open scoped Manifold ContDiff

open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **No disk is counted out of a class.** -/
theorem levelCount_eq_zero_of_notMem_spinGenerators' {x y : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hx : x ∈ D.spinGenerators s)
    (hy : y ∉ D.spinGenerators s) (J : D.StructurePath) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x : D.SymProduct) (y : D.SymProduct) n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero J
      (fun φ _ => hy ((mem_spinGenerators_iff_joined' D hx).2 ⟨φ⟩)) _

end FloerAnalysis.SpinClass
