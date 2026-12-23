/-
A counting identity for the exponents of the braid word of a grid diagram.
-/
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Grid.AlexanderIntegral

/-!
# A counting identity for the braid word of a grid diagram

The braid of a grid diagram (`Canon.Lemmas.Grid.BraidWord`) has a strand in every row met by a
vertical line between two columns, and the position of a strand is the number of rows met
below it (`Grid.Diagram.rankBefore`).  A row is met before the column `c` exactly if its `O`
lies on the left of `c`, minus one if its `X` lies on the left of `c`, plus one if its `X` lies
on the left of its `O`; so every position is a sum of indicators over the rows, and sums of
positions become counts of pairs of decorations.  Counting the pairs of an `X` and an `O` once
by their columns and once by their rows gives the identity between the numbers of
non-inversions of the two permutations of a grid diagram, the positions of its strands and
the number of strands that relates the exponent of the state sum to the exponent sum of the
braid.

## Main statements

* `Grid.Diagram.rankBefore_cast`: the position of a strand as a sum of indicators.
* `Grid.Diagram.braidStrands_cast`: the number of strands as a sum of indicators.
* `Grid.Diagram.pairCount_sub_pairCount_add_rankBefore`: the counting identity
  `I(O, O) - I(X, X) + 2 F - ∑ i, rank_{i+1}(O i) - ∑ i, rank_i(X i) = n - m`.
-/

open Finset

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The `O` and the `X` of a row lie in different columns. -/
theorem symm_O_ne_symm_X (G : Diagram n) (j : Fin n) : G.O.symm j ≠ G.X.symm j := by
  intro h
  apply G.O_ne_X (G.O.symm j)
  rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

/-- The position of a strand as a sum of indicators: the rows below `j` with their `O` on the
left of the column `c`, minus those with their `X` on the left of `c`, plus those whose `X`
lies on the left of their `O`. -/
theorem rankBefore_cast (G : Diagram n) (c : ℕ) (j : Fin n) :
    (G.rankBefore c j : ℤ) =
      (∑ a : Fin n, if G.O a < j ∧ (a : ℕ) < c then (1 : ℤ) else 0) -
        (∑ b : Fin n, if G.X b < j ∧ (b : ℕ) < c then (1 : ℤ) else 0) +
        ∑ j' : Fin n, if j' < j ∧ G.X.symm j' < G.O.symm j' then (1 : ℤ) else 0 := by
  have hO := Equiv.sum_comp G.O
    (fun j' : Fin n => if j' < j ∧ ((G.O.symm j' : Fin n) : ℕ) < c then (1 : ℤ) else 0)
  have hX := Equiv.sum_comp G.X
    (fun j' : Fin n => if j' < j ∧ ((G.X.symm j' : Fin n) : ℕ) < c then (1 : ℤ) else 0)
  simp only [Equiv.symm_apply_apply] at hO hX
  rw [hO, hX, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  unfold rankBefore rowsBefore
  rw [Finset.card_filter, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun j' _ => ?_
  have hne : ((G.O.symm j' : Fin n) : ℕ) ≠ G.X.symm j' := fun h =>
    G.symm_O_ne_symm_X j' (Fin.ext h)
  simp only [Fin.lt_def]
  split_ifs <;> omega

/-- The number of strands as a sum of indicators over the rows. -/
theorem braidStrands_cast (G : Diagram n) :
    (G.braidStrands : ℤ) = ∑ j : Fin n, if G.X.symm j ≤ G.O.symm j then (1 : ℤ) else 0 := by
  unfold braidStrands rowsBefore
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : ((G.O.symm j : Fin n) : ℕ) ≠ G.X.symm j := fun h =>
    G.symm_O_ne_symm_X j (Fin.ext h)
  simp only [Fin.le_def]
  split_ifs <;> omega

/-- The pairs of a column `b` and a column `i` with the `X` of `b` below the `O` of `i` and `b`
not on the right of `i`, minus the pairs with the `O` of `i` below the `X` of `b` and `i` on the
left of `b`, are as many as the rows whose `X` lies on the right of their `O`. -/
theorem sum_sum_ite_sub_sum_sum_ite (G : Diagram n) :
    (∑ i : Fin n, ∑ b : Fin n, if G.X b < G.O i ∧ (b : ℕ) < i + 1 then (1 : ℤ) else 0) -
        (∑ i : Fin n, ∑ a : Fin n, if G.O a < G.X i ∧ (a : ℕ) < i then (1 : ℤ) else 0) =
      (n : ℤ) - G.braidStrands := by
  -- the three counts into which the difference splits
  have hS1 : (∑ i : Fin n, ∑ b : Fin n, if b ≤ i then (1 : ℤ) else 0) -
      (∑ i : Fin n, ∑ b : Fin n, if G.O i < G.X b then (1 : ℤ) else 0) = n := by
    have e1 : (∑ i : Fin n, ∑ b : Fin n, if G.O i < G.X b then (1 : ℤ) else 0) =
        ∑ i : Fin n, ∑ b : Fin n, if b < i then (1 : ℤ) else 0 := by
      have e2 : ∀ k : Fin n, (∑ b : Fin n, if k < G.X b then (1 : ℤ) else 0) =
          ∑ j : Fin n, if k < j then (1 : ℤ) else 0 := fun k =>
        Equiv.sum_comp G.X fun j : Fin n => if k < j then (1 : ℤ) else 0
      simp only [e2]
      rw [Equiv.sum_comp G.O fun k : Fin n => ∑ j : Fin n, if k < j then (1 : ℤ) else 0]
      exact Finset.sum_comm
    rw [e1, ← Finset.sum_sub_distrib]
    have e3 : ∀ i : Fin n, ((∑ b : Fin n, if b ≤ i then (1 : ℤ) else 0) -
        ∑ b : Fin n, if b < i then (1 : ℤ) else 0) = 1 := by
      intro i
      rw [← Finset.sum_sub_distrib]
      have e4 : ∀ b : Fin n, ((if b ≤ i then (1 : ℤ) else 0) - if b < i then (1 : ℤ) else 0) =
          if b = i then 1 else 0 := by
        intro b
        simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff]
        split_ifs <;> omega
      simp only [e4, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [e3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hS3 : (∑ i : Fin n, ∑ b : Fin n, if b ≤ i ∧ G.X b = G.O i then (1 : ℤ) else 0) =
      G.braidStrands := by
    rw [braidStrands_cast,
      ← Equiv.sum_comp G.O fun j : Fin n => if G.X.symm j ≤ G.O.symm j then (1 : ℤ) else 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.symm_apply_apply]
    have e5 : ∀ b : Fin n, (if b ≤ i ∧ G.X b = G.O i then (1 : ℤ) else 0) =
        if b = G.X.symm (G.O i) then (if G.X.symm (G.O i) ≤ i then 1 else 0) else 0 := by
      intro b
      by_cases hb : b = G.X.symm (G.O i)
      · subst hb
        simp
      · have hb' : G.X b ≠ G.O i := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
        simp [hb, hb']
    simp only [e5, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQ : (∑ i : Fin n, ∑ a : Fin n, if G.O a < G.X i ∧ (a : ℕ) < i then (1 : ℤ) else 0) =
      ∑ i : Fin n, ∑ b : Fin n, if G.O i < G.X b ∧ (i : ℕ) < b then (1 : ℤ) else 0 :=
    Finset.sum_comm
  rw [hQ, ← Finset.sum_sub_distrib, ← hS1, ← hS3, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

/-- **The counting identity for the exponents.**  With `I(σ, σ)` the number of pairs of columns
`i < i'` with `σ i < σ i'`, `F` the sum of the positions of all rows among the rows met before
the first column, and `m` the number of strands:
`I(O, O) - I(X, X) + 2 F - ∑ i, rank_{i+1}(O i) - ∑ i, rank_i(X i) = n - m`. -/
theorem pairCount_sub_pairCount_add_rankBefore (G : Diagram n) :
    (pairCount (markPoints G.O univ) (markPoints G.O univ) : ℤ) -
        pairCount (markPoints G.X univ) (markPoints G.X univ) +
        2 * ∑ j : Fin n, (G.rankBefore 0 j : ℤ) -
        ∑ i : Fin n, (G.rankBefore (i + 1) (G.O i) : ℤ) -
        ∑ i : Fin n, (G.rankBefore i (G.X i) : ℤ) = (n : ℤ) - G.braidStrands := by
  obtain ⟨L, hL⟩ : ∃ L : Fin n → ℤ, ∀ j : Fin n,
      (∑ j' : Fin n, if j' < j ∧ G.X.symm j' < G.O.symm j' then (1 : ℤ) else 0) = L j :=
    ⟨_, fun _ => rfl⟩
  rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints]
  simp only [rankBefore_cast, hL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hLO : ∑ i : Fin n, L (G.O i) = ∑ j : Fin n, L j := Equiv.sum_comp G.O L
  have hLX : ∑ i : Fin n, L (G.X i) = ∑ j : Fin n, L j := Equiv.sum_comp G.X L
  have h0O : (∑ j : Fin n, ∑ a : Fin n, if G.O a < j ∧ (a : ℕ) < 0 then (1 : ℤ) else 0) = 0 := by
    simp
  have h0X : (∑ j : Fin n, ∑ b : Fin n, if G.X b < j ∧ (b : ℕ) < 0 then (1 : ℤ) else 0) = 0 := by
    simp
  have hOO : (∑ i : Fin n, ∑ a : Fin n, if G.O a < G.O i ∧ (a : ℕ) < i + 1 then (1 : ℤ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.O i < G.O j then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      have hne : (a : ℕ) ≠ i := fun h => by
        rw [Fin.ext h] at h1
        exact lt_irrefl _ h1
      exact ⟨by rw [Fin.lt_def]; omega, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rw [Fin.lt_def] at h1; omega⟩
  have hXX : (∑ i : Fin n, ∑ b : Fin n, if G.X b < G.X i ∧ (b : ℕ) < i then (1 : ℤ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.X i < G.X j then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [Fin.lt_def (a := b)]
    exact and_comm
  have hPQ := G.sum_sum_ite_sub_sum_sum_ite
  linarith

end Diagram

end Grid

