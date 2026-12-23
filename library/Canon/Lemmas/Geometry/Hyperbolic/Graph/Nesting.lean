/-
A nested set of vertices makes an automorphism of a graph move points linearly.
-/
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.RCLike.Basic

/-!
# Nesting

Let an automorphism of a connected graph map a set `U` into itself so that the neighbours of the
`N`-th image of `U` lie in `U`. If `U` is neither empty nor everything, the orbit of a vertex
moves away at linear rate.

* `SimpleGraph.exists_linear_le_dist_of_nesting`.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Nested images of a set of vertices force linear displacement. -/
theorem exists_linear_le_dist_of_nesting (hG : G.Connected) (e : G ≃g G) (U : Set V) {N : ℕ}
    (hN : 0 < N) (hU : ∀ u ∈ U, e u ∈ U) (hadj : ∀ u ∈ U, ∀ v, G.Adj ((e ^ N) u) v → v ∈ U)
    {α γ : V} (hα : α ∈ U) (hγ : γ ∉ U) :
    ∃ (v : V) (a b : ℝ), 0 < a ∧ ∀ k : ℕ, a * k - b ≤ G.dist v ((e ^ k) v) := by
  have hpow : ∀ k, ∀ u ∈ U, (e ^ k) u ∈ U := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro u hu
      rw [pow_succ', RelIso.mul_apply]
      exact hU _ (ih u hu)
  -- a walk from a deep vertex stays in `U` for as many steps as its depth
  have hdeep : ∀ m, ∀ u ∈ U, ∀ v, ∀ w : G.Walk ((e ^ (m * N)) u) v, w.length ≤ m → v ∈ U := by
    intro m
    induction m with
    | zero =>
      intro u hu v w hw
      obtain rfl := Walk.eq_of_length_eq_zero (Nat.le_zero.1 hw)
      exact hpow _ u hu
    | succ m ih =>
      intro u hu v w hw
      match w with
      | .nil => exact hpow _ u hu
      | .cons' _ x _ h q =>
        obtain ⟨y, rfl⟩ : ∃ y, (e ^ (m * N)) y = x := (e ^ (m * N)).surjective x
        rw [add_one_mul, pow_add, RelIso.mul_apply, (e ^ (m * N)).map_rel_iff] at h
        exact ih y (hadj u hu y h) v q (by simpa using hw)
  refine ⟨α, 1 / N, G.dist γ α + 1, by positivity, fun k => ?_⟩
  have hlow : k / N < G.dist γ ((e ^ k) α) := by
    by_contra! hle
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist ((e ^ (k / N * N)) ((e ^ (k % N)) α)) γ
    refine hγ (hdeep _ _ (hpow _ α hα) _ w ?_)
    rwa [hw, dist_comm, ← RelIso.mul_apply, ← pow_add, Nat.div_add_mod' k N]
  have htri : G.dist γ ((e ^ k) α) ≤ G.dist γ α + G.dist α ((e ^ k) α) := hG.dist_triangle
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (k : ℝ) < ((k / N : ℕ) + 1) * N := by
    exact_mod_cast Nat.lt_mul_div_succ k hN |>.trans_eq (mul_comm _ _)
  have h2 : ((k / N : ℕ) : ℝ) + 1 ≤ G.dist γ α + G.dist α ((e ^ k) α) := by
    exact_mod_cast (Nat.succ_le_of_lt hlow).trans htri
  rw [one_div, inv_mul_eq_div]
  linarith [(div_lt_iff₀ hN').2 h1]

end SimpleGraph
