/-
Every manifold with a type D invariant has a collared diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Exists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.Collared

/-!
# Collared diagrams of manifolds with a type D invariant

The nice diagram behind the invariant of a smooth manifold is made tame, and a tame nice diagram
has a collar of its first annulus.

## Main results

* `FloerTheory.BorderedUniqueness.hasCollaredDiagram_of_isCFD`: **the collared diagram**.
-/

open Set Metric Topology BorderedFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **A parametrised manifold with an invariant has a collared diagram.** -/
theorem hasCollaredDiagram_of_isCFD {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M}
    {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    (h : IsCFD ((𝓡∂ 3).boundary M) φ N) : HasCollaredDiagram ((𝓡∂ 3).boundary M) φ := by
  obtain ⟨hφ, g, C, U, a, b, l, m, p₀, edge, low, up, P, N', hd, hn, hc, hidem, hδ, -⟩ := h
  obtain ⟨C', U', e, a', b', l', ht, ha, hb, hl⟩ := exists_isTameDiagram hφ hd
  exact hasCollaredDiagram_of_isTameDiagram hφ hd hn hc ⟨N', hidem, hδ⟩ ht ha hb hl

end FloerTheory.BorderedUniqueness

end
