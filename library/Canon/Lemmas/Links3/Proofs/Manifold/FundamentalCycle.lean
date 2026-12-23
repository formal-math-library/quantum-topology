import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Fundamental cycles

`Canon.IsFundamentalCycle` and `Manifold.IsFundamentalCycle` say of a singular chain that it
represents the fundamental class of an oriented manifold. The chains and the orientations of the two
versions correspond under the isomorphism `AlgebraicTopology.otherChainEquiv`, which sends each
singular simplex to itself, and the bijection `Manifold.Orientation.toOther`, which keeps the
orientation of each tangent space. Along them the two notions agree on every non-empty manifold. On
the empty manifold the first holds in every degree and the second in the degree of the dimension.

## Main results

* `isFundamentalCycle_iff`: the two notions agree on a non-empty manifold.
* `isFundamentalCycle_iff_finrank`: the comparison on an arbitrary manifold.
* `isFundamentalCycle_iff_finrank_of_isEmpty`,
  `isFundamentalCycle_of_isEmpty`: the empty manifold.
-/

open Module AlgebraicTopology
open scoped Manifold

namespace Published3.Links.FundamentalCycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ}

/-- A chain is a fundamental cycle in the official sense exactly when its degree is the dimension of
the manifold and it is one in the sense of the proofs. -/
theorem isFundamentalCycle_iff_finrank (o : Manifold.Orientation I M) (z : singularChain M n) :
    Manifold.IsFundamentalCycle o z ↔
      finrank ℝ E = n ∧ Canon.IsFundamentalCycle o.toOther (otherChainEquiv M n z) :=
  Manifold.isFundamentalCycle_iff_other

/-- On a non-empty oriented manifold the two notions of a fundamental cycle agree. -/
theorem isFundamentalCycle_iff [Nonempty M] (o : Manifold.Orientation I M)
    (z : singularChain M n) :
    Manifold.IsFundamentalCycle o z ↔
      Canon.IsFundamentalCycle o.toOther (otherChainEquiv M n z) := by
  refine (isFundamentalCycle_iff_finrank o z).trans (and_iff_right_of_imp fun h => ?_)
  obtain ⟨x, hx⟩ := (I.dense_interior (M := M)).nonempty
  obtain ⟨σ, s, b, hσ, -⟩ := h.2 x hx
  exact hσ.1

/-- On the empty manifold every chain is a fundamental cycle in the sense of the proofs. -/
theorem isFundamentalCycle_of_isEmpty [IsEmpty M] (o : Canon.ManifoldOrientation I M)
    (c : Canon.singularChains M n) : Canon.IsFundamentalCycle o c := by
  refine ⟨?_, fun x => isEmptyElim x⟩
  rw [Set.eq_univ_of_forall (s := I.boundary M) fun x => isEmptyElim x, Canon.chainsWithin_univ]
  exact AddSubgroup.mem_top _

/-- On the empty manifold a chain is a fundamental cycle in the official sense exactly when its
degree is the dimension. -/
theorem isFundamentalCycle_iff_finrank_of_isEmpty [IsEmpty M] (o : Manifold.Orientation I M)
    (z : singularChain M n) : Manifold.IsFundamentalCycle o z ↔ finrank ℝ E = n :=
  (isFundamentalCycle_iff_finrank o z).trans
    (and_iff_left (isFundamentalCycle_of_isEmpty o.toOther _))

end Published3.Links.FundamentalCycle
