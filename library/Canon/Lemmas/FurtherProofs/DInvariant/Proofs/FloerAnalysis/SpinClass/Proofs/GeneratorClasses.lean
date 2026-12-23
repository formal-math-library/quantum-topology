import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.SpinClassCount

/-!
# One class for each generator

Every generator of a diagram with analytic data has exactly one `Spin^c` class, and generators
joined by a class of Whitney disks have the same one, and conversely.  On a rational homology
sphere every class has generators.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.6 and Lemma 2.19.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.existsUnique_mem_spinGenerators`
* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.eq_of_mem_spinGenerators_of_whitneyClass`
* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.mem_spinGenerators_iff_joined`
* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.spinGenerators_nonempty`
-/

open scoped Manifold ContDiff

open Set Function HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **Every generator has exactly one class.** -/
theorem existsUnique_mem_spinGenerators (x : D.Generator) : ∃! s, x ∈ D.spinGenerators s := by
  have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he⟩ := exists_isLocalFrameOn o
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  obtain ⟨s, hs⟩ := exists_mem_spinGenerators D hw x
  exact ⟨s, hs, fun t ht => eq_of_mem_spinGenerators he D ht hs⟩

/-- **Joined generators have equal classes.** -/
theorem eq_of_mem_spinGenerators_of_whitneyClass {x y : D.Generator}
    {s t : Manifold.VectorFieldClass (𝓡 3) M} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators t)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) : s = t := by
  have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨e, he⟩ := exists_isLocalFrameOn o
  exact eq_of_mem_spinGenerators he D (mem_spinGenerators_of_whitneyClass D he hx φ) hy

/-- **The generators of a class** are those joined to any one of them. -/
theorem mem_spinGenerators_iff_joined {x y : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hx : x ∈ D.spinGenerators s) :
    y ∈ D.spinGenerators s ↔ Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct)) := by
  refine ⟨fun hy => joined_of_mem_spinGenerators D hx hy, fun ⟨φ⟩ => ?_⟩
  obtain ⟨t, ht, -⟩ := existsUnique_mem_spinGenerators D y
  exact eq_of_mem_spinGenerators_of_whitneyClass D hx ht φ ▸ ht

/-- **Every class of a rational homology sphere has generators.** -/
theorem spinGenerators_nonempty (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (hg : 0 < D.genus) (t : Manifold.VectorFieldClass (𝓡 3) M) :
    (D.spinGenerators t).Nonempty :=
  (spinGenerators_nonempty_and_joined hM D hg
    (fun x => (existsUnique_mem_spinGenerators D x).exists)
    (fun _ _ hx _ hy => joined_of_mem_spinGenerators D hx hy) t).1

end FurtherProofs.DInvariant.FloerAnalysis.SpinClass
