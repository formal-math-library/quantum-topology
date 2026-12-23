/-
Every manifold with a type D invariant has a collared diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.Collared
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Taming.Exists

/-!
# Collared diagrams of manifolds with a type D invariant

The nice diagram behind the invariant of a smooth manifold is made tame, and a tame nice diagram
has a collar of its first annulus.

This is the lemma of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.CollaredExists`, over
fewer files.

## Main results

* `FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness.hasCollaredDiagram_of_isCFD`
-/

open BorderedFloer FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff

namespace FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

/-- **A parametrised manifold with an invariant has a collared diagram.** -/
theorem hasCollaredDiagram_of_isCFD {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M}
    {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    (h : IsCFD ((𝓡∂ 3).boundary M) φ N) : HasCollaredDiagram ((𝓡∂ 3).boundary M) φ := by
  obtain ⟨hφ, g, C, U, a, b, l, m, p₀, edge, low, up, P, N', hd, hn, hc, hidem, hδ, -⟩ := h
  obtain ⟨C', U', e, a', b', l', ht, ha, hb, hl⟩ := exists_isTameDiagram hφ hd
  exact hasCollaredDiagram_of_isTameDiagram hφ hd hn hc ⟨N', hidem, hδ⟩ ht ha hb hl

end FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness
