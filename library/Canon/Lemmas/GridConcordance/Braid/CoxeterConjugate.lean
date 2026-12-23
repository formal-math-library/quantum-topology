/-
The products of a family along a path, each factor taken once, in any order.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group

/-!
# Coxeter words on a path are conjugate

Let the members of a family `g` in a group commute unless their indices are neighbours.  Then
the products of `g 0, …, g (k - 1)`, each taken once, in any order, are conjugate.  For a list
ending in the largest index, the largest factor commutes with all but its neighbour, so it moves
next to it, and the two become one factor of a shorter family.

## Main results

* `GridConcordance.isConj_prod_of_perm_range`: every order gives a conjugate of the product in
  increasing order.
-/

namespace GridConcordance

variable {G : Type*} [Group G]

/-- In any order, each factor taken once, the product of a family of which only neighbours fail to
commute is conjugate to the product in increasing order. -/
theorem isConj_prod_of_perm_range : ∀ {k : ℕ} {g : ℕ → G},
    (∀ i j, i + 2 ≤ j → j < k → Commute (g i) (g j)) → ∀ {l : List ℕ},
      l.Perm (List.range k) → IsConj (l.map g).prod ((List.range k).map g).prod
  | 0, _, _, l, hl => by rw [List.range_zero, List.perm_nil] at hl; rw [hl, List.range_zero]
  | 1, _, _, l, hl => by
    rw [List.range_one, List.perm_singleton] at hl
    rw [hl, List.range_one]
  | k + 2, g, hg, l, hl => by
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem (hl.mem_iff.2 (List.self_mem_range_succ (n := k + 1)))
    -- rotate the largest index to the end
    have hrot : IsConj ((P ++ (k + 1) :: Q).map g).prod
        (((Q ++ P) ++ [k + 1]).map g).prod := by
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.map_nil,
        List.prod_nil, mul_one]
      exact isConj_iff.2 ⟨((P.map g).prod * g (k + 1))⁻¹, by group⟩
    have hZ : (Q ++ P).Perm (List.range (k + 1)) := by
      have h' : ((k + 1) :: (Q ++ P)).Perm (List.range (k + 1) ++ [k + 1]) :=
        ((List.perm_append_comm.cons _).trans List.perm_middle.symm).trans
          (hl.trans (.of_eq List.range_succ))
      exact (h'.trans List.perm_append_comm).cons_inv
    refine hrot.trans ?_
    generalize Q ++ P = Z at hZ ⊢
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hZ.mem_iff.2 (List.self_mem_range_succ (n := k)))
    have hnd : (A ++ k :: B).Nodup := hZ.nodup_iff.2 List.nodup_range
    have hlt : ∀ x ∈ A ++ B, x < k := fun x hx => by
      have h1 : x ∈ A ++ k :: B := by
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        exact hx.imp_right Or.inr
      have h2 := List.mem_range.1 (hZ.mem_iff.1 h1)
      have h3 : x ≠ k := fun e => (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 hnd)).1 (e ▸ hx)
      omega
    -- merge the two largest factors
    set g' : ℕ → G := Function.update g k (g k * g (k + 1)) with hg'
    have hlow : ∀ x, x < k → g' x = g x := fun x hx => Function.update_of_ne hx.ne _ _
    have hmap : ∀ C : List ℕ, (∀ x ∈ C, x < k) → C.map g' = C.map g := fun C hC =>
      List.map_congr_left fun x hx => hlow x (hC x hx)
    have hcomm : ∀ i j, i + 2 ≤ j → j < k + 1 → Commute (g' i) (g' j) := fun i j hij hj => by
      rw [hlow i (by omega)]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [hlow j hjk]
        exact hg i j hij (by omega)
      · obtain rfl : j = k := by omega
        rw [hg', Function.update_self]
        exact (hg i j hij (by omega)).mul_right (hg i (j + 1) (by omega) (by omega))
    have hB : Commute (g (k + 1)) (B.map g).prod :=
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        have := hlt x (List.mem_append_right _ hx)
        exact (hg x (k + 1) (by omega) (by omega)).symm
    convert isConj_prod_of_perm_range hcomm hZ using 1
    · simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.map_nil,
        List.prod_nil, mul_one]
      rw [hmap A fun x hx => hlt x (List.mem_append_left _ hx),
        hmap B fun x hx => hlt x (List.mem_append_right _ hx), hg', Function.update_self]
      simp only [mul_assoc]
      rw [hB.eq]
    · rw [List.range_succ (n := k + 1), List.range_succ (n := k)]
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.map_nil,
        List.prod_nil, mul_one]
      rw [hmap _ fun x hx => List.mem_range.1 hx, hg', Function.update_self, mul_assoc]

end GridConcordance
