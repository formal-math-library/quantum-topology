/-
Orbits of the group of a complete hyperbolic structure: nearest points of an orbit and the least
displacement of a point.
-/
import Canon.Hyperbolic.Manifold
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Distances to the orbits of the group of a complete hyperbolic structure

Let `Γ` be the group of a complete hyperbolic structure, which acts freely and properly
discontinuously on `H³`.

* `Hyperbolic.CompleteStructure.finite_setOf_mem_dist_le`: only finitely many elements of `Γ`
  move a point `q` to within a given distance of a point `p`.
* `Hyperbolic.CompleteStructure.exists_mem_forall_dist_le`: the orbit of `q` has a point nearest
  to `p`.
* `Hyperbolic.CompleteStructure.exists_pos_forall_mem_dist_lt`: the nontrivial elements of `Γ`
  move a point `q` by at least some positive distance.
* `Hyperbolic.CompleteStructure.exists_mem_ne_one_forall_dist_le`: if `Γ` is not trivial, some
  nontrivial element of `Γ` moves `p` by the least distance.
-/

namespace Hyperbolic

namespace CompleteStructure

open Metric

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Only finitely many elements of the group of a complete hyperbolic structure move the point
`q` into the closed ball of radius `R` about `p`. -/
theorem finite_setOf_mem_dist_le (p q : UpperHalfSpace) (R : ℝ) :
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧ dist p (γ q) ≤ R}.Finite := by
  refine (S.properlyDiscontinuous p (max R (dist p q))).subset
    fun γ hγ => ⟨hγ.1, γ q, ⟨q, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall, dist_comm]
    exact le_max_right _ _
  · rw [mem_closedBall, dist_comm]
    exact hγ.2.trans (le_max_left _ _)

/-- The orbit of `q` under the group of a complete hyperbolic structure has a point nearest to
`p`: there is `γ` in the group with `d(p, γ q) ≤ d(p, γ' q)` for all `γ'` in the group. -/
theorem exists_mem_forall_dist_le (p q : UpperHalfSpace) :
    ∃ γ ∈ S.Γ, ∀ γ' ∈ S.Γ, dist p (γ q) ≤ dist p (γ' q) := by
  obtain ⟨γ, hγ, hmin⟩ := Set.exists_min_image _ (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
    dist p (γ q)) (S.finite_setOf_mem_dist_le p q (dist p q)) ⟨1, S.Γ.one_mem, le_rfl⟩
  refine ⟨γ, hγ.1, fun γ' hγ' => ?_⟩
  by_cases h : dist p (γ' q) ≤ dist p q
  · exact hmin γ' ⟨hγ', h⟩
  · exact hγ.2.trans (not_le.1 h).le

/-- The nontrivial elements of the group of a complete hyperbolic structure move a point by at
least a positive distance: for every point `q` there is `ρ > 0` such that an element of the group
that moves `q` by less than `ρ` is the identity. -/
theorem exists_pos_forall_mem_dist_lt (q : UpperHalfSpace) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ γ ∈ S.Γ, dist q (γ q) < ρ → γ = 1 := by
  by_cases hne :
      ({γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧ dist q (γ q) ≤ 1} \ {1}).Nonempty
  · obtain ⟨γ₀, hγ₀, hmin⟩ := Set.exists_min_image _
      (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace => dist q (γ q))
      ((S.finite_setOf_mem_dist_le q q 1).sdiff (t := {1})) hne
    have hpos : 0 < dist q (γ₀ q) := by
      refine dist_pos.2 fun h => hγ₀.2 ?_
      exact S.free γ₀ hγ₀.1.1 q h.symm
    refine ⟨dist q (γ₀ q), hpos, fun γ hγ hlt => ?_⟩
    by_contra h1
    exact absurd (hmin γ ⟨⟨hγ, hlt.le.trans hγ₀.1.2⟩, h1⟩) (not_le.2 hlt)
  · refine ⟨1, one_pos, fun γ hγ hlt => ?_⟩
    by_contra h1
    exact hne ⟨γ, ⟨hγ, hlt.le⟩, h1⟩

/-- If the group of a complete hyperbolic structure is not trivial, then among its nontrivial
elements there is one that moves the point `p` by the least distance. -/
theorem exists_mem_ne_one_forall_dist_le (h : S.Γ ≠ ⊥) (p : UpperHalfSpace) :
    ∃ γ₀ ∈ S.Γ, γ₀ ≠ 1 ∧ ∀ γ ∈ S.Γ, γ ≠ 1 → dist p (γ₀ p) ≤ dist p (γ p) := by
  obtain ⟨γ₁, hγ₁, hne₁'⟩ := S.Γ.bot_or_exists_ne_one.resolve_left h
  obtain ⟨γ₀, hγ₀, hmin⟩ := Set.exists_min_image _
    (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace => dist p (γ p))
    ((S.finite_setOf_mem_dist_le p p (dist p (γ₁ p))).sdiff (t := {1}))
    ⟨γ₁, ⟨hγ₁, le_rfl⟩, hne₁'⟩
  refine ⟨γ₀, hγ₀.1.1, hγ₀.2, fun γ hγ hγ1 => ?_⟩
  by_cases hle : dist p (γ p) ≤ dist p (γ₁ p)
  · exact hmin γ ⟨⟨hγ, hle⟩, hγ1⟩
  · exact hγ₀.1.2.trans (not_le.1 hle).le

end CompleteStructure

end Hyperbolic
