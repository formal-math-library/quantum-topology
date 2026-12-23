/-
Integrality of the Alexander function of a grid diagram of a knot.
-/
import Canon.Lemmas.Grid.GradingRect
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Alexander function of a knot diagram is integral

For a grid diagram `G` of a knot, of grid number `n`, and a grid state `x`, four times the
Alexander function is `4 (I(x, X) - I(x, O)) + 2 (I(O, O) - I(X, X) - (n - 1))`, because
`I(O, x) = I(x, O) - n` for the set of all decorations of one kind.  The number
`I(X, X) + I(O, O)` has the parity of the permutation that takes a column to the next one along
the knot, which is a cycle of length `n`; so the second summand is divisible by four as well.

## Main results

* `Grid.pairCount_markPoints_univ_statePoints`: `I(O, x) = I(x, O) - n`.
* `Grid.sign_mul_sign_eq_neg_one_pow`: `sign σ * sign τ = (-1) ^ (I(σ, σ) + I(τ, τ))`.
* `Grid.Diagram.exists_int_alexander`: the Alexander function of a grid diagram of a knot takes
  integral values.
-/

namespace Grid

open Equiv Finset

variable {n : ℕ}

section Integrality

/-- `I(O, O')` for two sets of decorations. -/
theorem pairCount_markPoints_markPoints (σ τ : Perm (Fin n)) (s t : Finset (Fin n)) :
    (pairCount (markPoints σ s) (markPoints τ t) : ℤ) =
      ∑ i ∈ s, ∑ j ∈ t, if i < j ∧ σ i < τ j then 1 else 0 := by
  unfold markPoints
  rw [pairCount_image_image]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [Fin.lt_def]
    omega
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)

/-- Twice the number of pairs `i ≤ j` of elements of `Fin n` is `n ^ 2 + n`. -/
theorem two_mul_sum_sum_le (n : ℕ) :
    2 * ∑ i : Fin n, ∑ j : Fin n, (if i ≤ j then (1 : ℤ) else 0) = (n : ℤ) ^ 2 + n := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      ((if i ≤ j then (1 : ℤ) else 0) + (if j ≤ i then 1 else 0)) = (n : ℤ) ^ 2 + n := by
    have h : ∀ i j : Fin n, ((if i ≤ j then (1 : ℤ) else 0) + (if j ≤ i then 1 else 0)) =
        1 + (if i = j then 1 else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h.le, not_le.mpr h, h.ne]
      · simp [h]
      · simp [h.le, not_le.mpr h, h.ne']
    simp_rw [h, Finset.sum_add_distrib]
    simp
    ring
  rw [← h1]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin n => if j ≤ i then (1 : ℤ) else 0)]
  ring

/-- For a grid state `x` and the set of all decorations of one kind, `I(O, x) = I(x, O) - n`. -/
theorem pairCount_markPoints_univ_statePoints (x σ : Perm (Fin n)) :
    (pairCount (markPoints σ univ) (statePointsB x) : ℤ) =
      pairCount (statePointsB x) (markPoints σ univ) - n := by
  rw [pairCount_markPoints_statePoints, pairCount_statePoints_markPoints,
    Finset.sum_comm (f := fun i j : Fin n => if i < j ∧ σ i < x j then (1 : ℤ) else 0)]
  have h : ∀ i j : Fin n, (if j < i ∧ σ j < x i then (1 : ℤ) else 0) =
      (if i ≤ j ∧ x i ≤ σ j then 1 else 0) - (if i ≤ j then 1 else 0) -
        (if x i ≤ σ j then 1 else 0) + 1 := by
    intro i j
    by_cases h1 : i ≤ j <;> by_cases h2 : x i ≤ σ j <;>
      simp [h1, h2, not_lt.mpr, not_le.mp]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if x i ≤ σ j then (1 : ℤ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if i ≤ j then (1 : ℤ) else 0) :=
    calc ∑ i : Fin n, ∑ j : Fin n, (if x i ≤ σ j then (1 : ℤ) else 0)
        = ∑ u : Fin n, ∑ j : Fin n, (if u ≤ σ j then (1 : ℤ) else 0) :=
          Equiv.sum_comp x fun u => ∑ j : Fin n, if u ≤ σ j then (1 : ℤ) else 0
      _ = ∑ u : Fin n, ∑ v : Fin n, (if u ≤ v then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun u _ =>
            Equiv.sum_comp σ fun v => if u ≤ v then (1 : ℤ) else 0
  have h4 := two_mul_sum_sum_le n
  rw [h3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith [h4]

/-- The product of the signs of two permutations of `Fin n` is `(-1) ^ (I(σ, σ) + I(τ, τ))`,
where `I(σ, σ)` counts the pairs of decorations of the kind `σ` of which the second lies to the
upper right of the first. -/
theorem sign_mul_sign_eq_neg_one_pow (σ τ : Perm (Fin n)) :
    ((Perm.sign σ : ℤˣ) : ℤ) * ((Perm.sign τ : ℤˣ) : ℤ) =
      (-1) ^ (pairCount (markPoints σ univ) (markPoints σ univ) +
        pairCount (markPoints τ univ) (markPoints τ univ)) := by
  have key : ∀ ρ : Perm (Fin n), pairCount (markPoints ρ univ) (markPoints ρ univ) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if ρ i < ρ j then 1 else 0 := by
    intro ρ
    have h := pairCount_markPoints_markPoints ρ ρ univ univ
    have h' : (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ ρ i < ρ j then (1 : ℤ) else 0) =
        ((∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if ρ i < ρ j then 1 else 0 : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => i < j)]
      have h0 : ∑ j ∈ univ.filter (fun j => ¬ i < j),
          (if i < j ∧ ρ i < ρ j then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_filter] at hj
          simp [hj.2]
      rw [h0, add_zero]
      have hf : univ.filter (fun j => i < j) = Finset.Ioi i := by ext j; simp
      rw [hf]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioi] at hj
      simp [hj]
    exact_mod_cast h.trans h'
  rw [key σ, key τ, Perm.sign_eq_prod_prod_Ioi σ, Perm.sign_eq_prod_prod_Ioi τ]
  simp only [Units.coe_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h1 : σ i < σ j <;> by_cases h2 : τ i < τ j <;> simp [h1, h2]

namespace Diagram

/-- For a grid diagram of a knot of grid number `n`, the permutation of the columns along the
knot is a cycle of length `n`: its sign is `(-1) ^ (n + 1)`. -/
theorem sign_next_of_forall_comp_eq (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (hn : 0 < n) : Perm.sign G.next = (-1) ^ (n + 1) := by
  have hc : G.next.IsCycle :=
    ⟨⟨0, hn⟩, G.next_ne _, fun y _ => G.comp_eq_comp_iff.1 (hG _ _)⟩
  have hs : G.next.support = univ := by
    ext i
    simp [G.next_ne i]
  rw [hc.sign, hs, Finset.card_univ, Fintype.card_fin, pow_succ]
  simp

/-- The Alexander function of a grid diagram of a knot takes integral values. -/
theorem exists_int_alexander (G : Diagram n) (hG : ∀ i j, G.comp i = G.comp j)
    (x : Perm (Fin n)) (c : G.Component) : ∃ a : ℤ, G.alexander x c = a := by
  obtain ⟨i₀, rfl⟩ := G.comp_surjective c
  have hn : 0 < n := i₀.pos
  have hcol : G.columns (G.comp i₀) = univ := by
    ext j
    simp [G.mem_columns, hG j i₀]
  have hnum : G.numO (G.comp i₀) = n := by
    simp [numO, hcol]
  have hsign :
      ((Perm.sign G.X : ℤˣ) : ℤ) * ((Perm.sign G.O : ℤˣ) : ℤ) = (-1) ^ (n + 1) := by
    have h := G.sign_next_of_forall_comp_eq hG hn
    rw [next, Perm.sign_mul, Perm.sign_inv] at h
    have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h
    simpa using h'
  have hpar : Even (pairCount (markPoints G.X univ) (markPoints G.X univ) +
      pairCount (markPoints G.O univ) (markPoints G.O univ) + (n + 1)) := by
    have h := sign_mul_sign_eq_neg_one_pow G.X G.O
    rw [hsign] at h
    have h2 : (-1 : ℤ) ^ (pairCount (markPoints G.X univ) (markPoints G.X univ) +
        pairCount (markPoints G.O univ) (markPoints G.O univ) + (n + 1)) = 1 := by
      rw [pow_add, ← h, ← pow_add, ← two_mul, pow_mul]
      simp
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h2
  obtain ⟨k, hk⟩ := hpar
  refine ⟨(pairCount (statePointsB x) (markPoints G.X univ) : ℤ) -
    pairCount (statePointsB x) (markPoints G.O univ) + k -
    pairCount (markPoints G.X univ) (markPoints G.X univ) - n, ?_⟩
  unfold alexander
  rw [hcol, hnum]
  unfold symPairCount
  rw [pairCount_markPoints_univ_statePoints x G.X, pairCount_markPoints_univ_statePoints x G.O]
  have hk' : (pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) =
      2 * k - pairCount (markPoints G.X univ) (markPoints G.X univ) - n - 1 := by
    have := congrArg (fun m : ℕ => (m : ℤ)) hk
    push_cast at this
    linarith
  rw [hk', Rat.mkRat_eq_div]
  push_cast
  ring

end Diagram

end Integrality

end Grid
