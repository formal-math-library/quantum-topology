/-
The type D invariant of an oriented parametrised manifold is extendable.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.NiceStructure
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.Extendable

/-!
# Invariants are extendable

A type D invariant is the structure of a nice analytic diagram, so it is extendable.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.isExtendable_of_isCFD`: the invariant is extendable.
-/

open scoped Manifold ContDiff
open BorderedFloer

namespace FloerTheory.BorderedUniqueness.Extend

/-- **A type D invariant of an oriented manifold with torus boundary is extendable.** -/
theorem isExtendable_of_isCFD {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M)) {φ : ℝ × ℝ → M} {n : ℕ} {N : TypeD (Fin n)}
    (h : IsCFD ((𝓡∂ 3).boundary M) φ N) : N.IsExtendable := by
  obtain ⟨_, _, _, _, _, hN⟩ := exists_niceStructure ho h
  exact isExtendable_of_hasNiceStructure hN

end FloerTheory.BorderedUniqueness.Extend
