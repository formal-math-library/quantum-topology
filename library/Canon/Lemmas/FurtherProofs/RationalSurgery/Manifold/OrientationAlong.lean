/-
Chains which represent the orientation along a compact set, and cochains which vanish off it.
-/
import Canon.Lemmas.Manifold.LocalCycle

/-!
# Chains representing the orientation along a compact set

Let `K` be a compact set of interior points of an oriented manifold of dimension `n`.  A chain
`μ` of degree `n` *represents the orientation along `K`* when its boundary misses `K` and `μ`
represents the orientation at every point of `K` (`Manifold.IsLocalCycleAt`).  Two such chains
are homologous relative to the complement of `K`, so a cocycle of degree `n` which vanishes on
the chains missing `K` takes the same value on both.  The cup product of any cochain with a
cochain `η` that vanishes on the chains missing `K` vanishes on these chains too; so the values
on `μ` of the cup products `ψ ∪ η`, for cocycles `ψ` and `η`, do not depend on `μ`.

## Main results

* `Manifold.IsLocalCycleAt.neg_of_toFun_eq_neg`: reversing the orientation.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Reversing the orientation replaces a chain which represents the orientation at a point by
its negative. -/
theorem IsLocalCycleAt.neg_of_toFun_eq_neg {o o' : Manifold.Orientation I M} {n : ℕ}
    {z : singularChain M n} {x : M} (ho : o'.toFun x = -o.toFun x) (h : IsLocalCycleAt o z x) :
    IsLocalCycleAt o' (-z) x := by
  obtain ⟨a, b, t₀, τ, w, u, c, hab, hor, ht₀, hsum, hτ, hu, hw⟩ := h
  refine ⟨a, b, t₀, τ, -w, -u, -c, hab, ?_, ht₀, hsum, hτ, Submodule.neg_mem _ hu, ?_⟩
  · rcases hor with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact Or.inr ⟨by rw [ho, hb]; exact (neg_neg (o.toFun x)).symm, by rw [hc]⟩
    · exact Or.inl ⟨by rw [ho, hb], by rw [hc, neg_neg]⟩
  · rw [map_neg, hw, Finsupp.single_neg]
    abel

end FurtherProofs.RationalSurgery.Manifold
