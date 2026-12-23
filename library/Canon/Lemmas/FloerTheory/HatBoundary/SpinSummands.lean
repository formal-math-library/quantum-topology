/-
The hat differential respects the Spin^c classes of the generators.
-/
import Canon.BorderedFloer.Invariants.HatBoundary
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators

/-!
# The summands of the hat complex

The differential has a coefficient only between generators joined by a class of Whitney disks, and
such generators have one class `s_z`.  So on a manifold with a frame, as every closed oriented
three-manifold is, the hat complex is the sum of its `Spin^c` parts, for every family `J`.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Sections 2.6 and 4.1.

## Main results

* `FloerTheory.HatBoundary.nonempty_whitneyClass_of_hatBoundaryMap_ne_zero`: joined generators.
* `FloerTheory.HatBoundary.hatBoundaryMap_mem_supported`: the parts are kept.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerTheory.HatBoundary

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A coefficient of the differential is zero unless the generators are joined by a class of
Whitney disks. -/
theorem nonempty_whitneyClass_of_hatBoundaryMap_ne_zero (D : AnalyticDiagram o)
    (J : D.StructurePath) {x y : D.Generator}
    (h : D.hatBoundaryMap J (Finsupp.single x 1) y ≠ 0) :
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) := by
  by_contra hne
  rw [AnalyticDiagram.hatBoundaryMap, Finsupp.linearCombination_single, one_smul] at h
  refine h (finsum_induction (p := fun f : D.Generator →₀ ZMod 2 => f y = 0) rfl
    (fun f g hf hg => by simp [hf, hg]) fun z => ?_)
  rcases eq_or_ne z y with rfl | hz
  · rw [Finsupp.single_eq_same]
    exact finsum_eq_zero_of_forall_eq_zero fun φ => (hne ⟨φ⟩).elim
  · exact Finsupp.single_eq_of_ne' hz

/-- **The differential keeps each `Spin^c` part.**  On a manifold with a frame it sends the span
of the generators of class `s` to itself. -/
theorem hatBoundaryMap_mem_supported [CompactSpace M]
    {e : Fin 3 → (q : M) → TangentSpace (𝓡 3) q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (D : AnalyticDiagram o)
    (J : D.StructurePath) (s : Manifold.VectorFieldClass (𝓡 3) M) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) :
    D.hatBoundaryMap J (Finsupp.single x 1) ∈
      Finsupp.supported (ZMod 2) (ZMod 2) (D.spinGenerators s) := by
  rw [Finsupp.mem_supported]
  intro y hy
  obtain ⟨φ⟩ := nonempty_whitneyClass_of_hatBoundaryMap_ne_zero D J (Finsupp.mem_support_iff.1 hy)
  exact FloerAnalysis.SpinClass.mem_spinGenerators_of_whitneyClass D he hx φ

end FloerTheory.HatBoundary
