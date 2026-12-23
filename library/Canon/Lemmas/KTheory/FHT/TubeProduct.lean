/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PontryaginProduct

/-!
# Products through any tube of the multiplication

The Pontryagin product of two classes may be formed with any equivariant projection of the matrices
on the Lie algebra and any open embedding that factors the multiplication in the standard way.

## Main definitions

* `KTheory.ConjugationTwisting.IsTubeProduct`: a product of two classes for some embedding.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}
  {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) H P)

/-- The class `y` is a product of `a` and `b` through a tube: some open embedding `j` of
`G × G × M`, `M` the matrices, in `G × M × 𝔤` that takes `(g, h, A)` to
`(g h, g (1 + r • (A - π A)), r • π A)`, for an equivariant projection `π` on the Lie algebra `𝔤` and
a positive scale `r`, takes the product of `a × b` with the Thom class of `M` to the product of `y`
with the Thom classes of `M` and of `𝔤 × ℝ^d`. -/
def IsTubeProduct [CompactSpace G] (μ : MultiplicationIso τ) (S : SpinOrientation G d)
    (a b y : τ.TwistedKDegree d) : Prop :=
  ∃ (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    (j : EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d))
    (hj : IsOpenEmbedding j.1)
    (hjX : ∀ q, (targetMap d).1 (j.1 q) = (sourceMap d).1 q)
    (ab : equivariantK0 (τ.pullback (pairMul d)).action)
    (abB : equivariantK0 (τ.pullback (sourceMap (G := G) d)).action)
    (yB : equivariantK0 (τ.pullback (baseMap (G := G) d)).action)
    (z : equivariantK0 (τ.pullback (targetMap (G := G) d)).action),
    (∀ A : AdjointSpace G, π A.out = A) ∧
    (∀ (g : G) (A : MatrixConj G), π (g • A) = g • π A) ∧
    (∃ f : MatrixConj G → ℝ, ∀ q,
      (j.1 q).1.1.2 = q.1.1.2 ∧ (j.1 q).2.2 = q.1.2.2 ∧
      (j.1 q).1.2.out =
        toMatrix G q.1.1.1.out * (1 + Real.exp (f q.2) • (q.2.out - (π q.2).out.out)) ∧
      (j.1 q).2.1 = Real.exp (f q.2) • π q.2) ∧
    (suspendedSquare μ d).IsProduct a.val b.val ab ∧
    τ.IsThomImage (pairMul d) S.matrices ab abB ∧
    τ.IsThomImage (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
      (Conjugation G)) S.matrices y.val yB ∧
    τ.IsThomImage (baseMap (G := G) d) S.lie yB z ∧
    τ.pushOpen (sourceMap d) (targetMap d) j hjX hj abB = z

end KTheory.ConjugationTwisting
