/-
Perturbations by exponentially decaying terms on balls.
-/
import Canon.Lemmas.LatticeDynamics.QuasiLocal
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponentially decaying terms of all radii

Once the balls about a site exhaust the system, terms of norm at most `e^{-μ s}` on the balls of
every radius `s ≥ 1` add up to finitely many terms on balls with the same rate of decay.

* `LatticeDynamics.exists_sum_range_eq_tsum`: the reduction.
-/

open Real Finset

namespace LatticeDynamics

variable {V : Type*} {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
  {G : SiteGeometry V}

/-- **Infinitely many radii reduce to finitely many** once the balls exhaust the sites. -/
theorem exists_sum_range_eq_tsum {μ : ℝ} (hμ : 0 < μ) {N : ℕ} (hN : 1 ≤ N)
    {u : V} (htop : P (G.ball u N) = ⊤) {Z : ℕ → A}
    (hsa : ∀ s, 1 ≤ s → IsSelfAdjoint (Z s)) (hmem : ∀ s, 1 ≤ s → Z s ∈ P (G.ball u s))
    (hZ : ∀ s, 1 ≤ s → ‖Z s‖ ≤ exp (-(μ * s))) :
    ∃ W : ℕ → A, ∑' s, Z (s + 1) = ∑ s ∈ range (N + 1), W s ∧ ∀ s < N + 1, IsSelfAdjoint (W s) ∧
      W s ∈ P (G.ball u s) ∧ ‖W s‖ ≤ (1 - exp (-μ))⁻¹ * exp (-(μ * s)) := by
  have hq : exp (-μ) < 1 := exp_lt_one_iff.2 (by linarith)
  have hc : 1 ≤ (1 - exp (-μ))⁻¹ :=
    (one_le_inv₀ (by linarith)).2 (by linarith [exp_pos (-μ)])
  have hpow : ∀ m j : ℕ, exp (-(μ * ((j + m : ℕ) : ℝ))) = exp (-(μ * m)) * exp (-μ) ^ j :=
    fun m j => by rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
  have hgeom := (summable_geometric_of_lt_one (exp_pos _).le hq).mul_left (exp (-(μ * N)))
  have hle : ∀ j, ‖Z (j + N)‖ ≤ exp (-(μ * N)) * exp (-μ) ^ j := fun j =>
    (hZ _ (by omega)).trans_eq (hpow N j)
  have hsum : Summable fun j => Z (j + N) := Summable.of_norm_bounded hgeom hle
  have hsum' : Summable fun s => Z (s + 1) := by
    refine (summable_nat_add_iff (N - 1)).1 ?_
    simpa only [add_assoc, Nat.sub_add_cancel hN] using hsum
  refine ⟨fun s => if s = 0 then 0 else if s < N then Z s else ∑' j, Z (j + N), ?_, fun s hs => ?_⟩
  · rw [Finset.sum_range_succ', if_pos rfl, add_zero, ← hsum'.sum_add_tsum_nat_add (N - 1),
      show N = N - 1 + 1 by omega, Finset.sum_range_succ, if_neg (Nat.succ_ne_zero _),
      if_neg (lt_irrefl _), Nat.add_sub_cancel]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) (tsum_congr fun j => ?_)
    · rw [if_neg (Nat.succ_ne_zero _), if_pos (by have := Finset.mem_range.1 hj; omega)]
    · rw [add_assoc]
  rcases Nat.eq_zero_or_pos s with rfl | h1
  · simp only [if_true]
    exact ⟨IsSelfAdjoint.zero _, zero_mem _,
      by rw [norm_zero]; exact mul_nonneg (zero_le_one.trans hc) (exp_pos _).le⟩
  simp only [if_neg h1.ne']
  have hsN : s ≤ N := Nat.lt_succ_iff.1 hs
  rcases lt_or_eq_of_le hsN with hlt | rfl
  · simp only [if_pos hlt]
    exact ⟨hsa s h1, hmem s h1, (hZ s h1).trans (le_mul_of_one_le_left (exp_pos _).le hc)⟩
  simp only [lt_irrefl, if_false]
  refine ⟨?_, by rw [htop]; trivial, ?_⟩
  · rw [isSelfAdjoint_iff, tsum_star]
    exact tsum_congr fun j => (hsa _ (by omega)).star_eq
  · refine (tsum_of_norm_bounded hgeom.hasSum hle).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le hq, mul_comm]

end LatticeDynamics
