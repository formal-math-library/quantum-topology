/-
Fundamental cycles of oriented manifolds: the official version and that with positive frames.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Port
import Canon.Lemmas.Port.Notions.Manifold.FundamentalCycle

/-!
# Fundamental cycles of an oriented manifold

`Port.IsFundamentalCycle` is about chains of Mathlib's singular complex, the official
`Manifold.IsFundamentalCycle` about finitely supported functions on singular simplices. The two
groups of chains are isomorphic, and in the dimension of the manifold the isomorphism matches the
fundamental cycles.

## Main results

* `Published2.Links.FundamentalCycle.isFundamentalCycle_iff`: the two notions agree.
-/

open AlgebraicTopology CategoryTheory Module
open scoped Manifold Simplicial

noncomputable section

namespace Published2.Links.FundamentalCycle

/-- Finitely supported functions on singular simplices as chains of Mathlib's singular complex. -/
def chainEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    singularChain X n ≃+ Port.singularChains X n :=
  otherChainEquiv X n

/-- The function with value `c` at one singular simplex becomes `c` times the chain of it. -/
theorem chainEquiv_single {X : Type} [TopologicalSpace X] {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (c : ℤ) :
    chainEquiv X n (Finsupp.single s c) =
      c • Port.SingularSimplex.toChain (SingularSimplex.toMap s) :=
  chainToOther_single s c

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Fundamental cycles agree.** An integral singular `n`-chain of an oriented manifold is a
fundamental cycle in the official sense exactly when `n` is the dimension of the manifold and the
chain is one in the sense of `Port.IsFundamentalCycle`, which says this of the dimension only if
the manifold has an interior point. -/
theorem isFundamentalCycle_iff {o : Manifold.Orientation I M} {n : ℕ} {z : singularChain M n} :
    Manifold.IsFundamentalCycle o z ↔ finrank ℝ E = n ∧
      Port.IsFundamentalCycle (PortOrientation.equiv I M o) (chainEquiv M n z) :=
  Manifold.isFundamentalCycle_iff_other

end Published2.Links.FundamentalCycle

end
