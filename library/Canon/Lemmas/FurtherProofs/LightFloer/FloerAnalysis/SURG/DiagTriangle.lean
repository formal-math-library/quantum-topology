/-
Lemmas of `DiagTriangle`, with lighter imports.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# The triangle beside a generator

The lemmas of `FloerAnalysis.SURG.DiagTriangle` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Surgery.mem_circleSet_of_mem_torus'`
-/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FloerAnalysis.Surgery

/-- A point of a torus has its points on the curves. -/
theorem mem_circleSet_of_mem_torus' {S : Type*} [TopologicalSpace S] {d : ℕ}
    {c : Fin d → Circle → S} {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ c)) {q : S}
    (hq : q ∈ points x) : q ∈ circleSet c := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
  exact mem_iUnion.2 ⟨i, hp i⟩

end FloerAnalysis.Surgery
