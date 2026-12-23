/-
The coordinates of the cross product of two imaginary octonions.
-/
import Canon.LieSuper.Classical

/-!
# The coordinates of the cross product of two imaginary octonions

* `Published2.Octonion.octCross_eq`: the seven coordinates of `u × v`.
-/

open LieSuperalgebraB

namespace Published2.Octonion

/-- The three pairs of imaginary units of which the `a`-th unit is the product. -/
private def factors (a : Fin 7) : Fin 3 → Fin 7 × Fin 7 :=
  ![![(1, 2), (3, 4), (6, 5)], ![(2, 0), (3, 5), (4, 6)], ![(0, 1), (3, 6), (5, 4)],
    ![(4, 0), (5, 1), (6, 2)], ![(0, 3), (6, 1), (2, 5)], ![(1, 3), (0, 6), (4, 2)],
    ![(1, 4), (5, 0), (2, 3)]] a

/-- The products of the imaginary units. -/
private theorem octSign_eq_sum : ∀ a i b : Fin 7,
    (if i ≠ b ∧ i.succ ^^^ b.succ = a.succ then octSign i.succ b.succ else 0) =
      ∑ k, ((if (i, b) = factors a k then 1 else 0) - if (b, i) = factors a k then 1 else 0) := by
  decide +kernel

/-- The seven coordinates of the cross product of two imaginary octonions. -/
theorem octCross_eq {K : Type*} [Field K] (u v : Fin 7 → K) : octCross u v =
    ![u 1 * v 2 - u 2 * v 1 + (u 3 * v 4 - u 4 * v 3) + (u 6 * v 5 - u 5 * v 6),
      u 2 * v 0 - u 0 * v 2 + (u 3 * v 5 - u 5 * v 3) + (u 4 * v 6 - u 6 * v 4),
      u 0 * v 1 - u 1 * v 0 + (u 3 * v 6 - u 6 * v 3) + (u 5 * v 4 - u 4 * v 5),
      u 4 * v 0 - u 0 * v 4 + (u 5 * v 1 - u 1 * v 5) + (u 6 * v 2 - u 2 * v 6),
      u 0 * v 3 - u 3 * v 0 + (u 6 * v 1 - u 1 * v 6) + (u 2 * v 5 - u 5 * v 2),
      u 1 * v 3 - u 3 * v 1 + (u 0 * v 6 - u 6 * v 0) + (u 4 * v 2 - u 2 * v 4),
      u 1 * v 4 - u 4 * v 1 + (u 5 * v 0 - u 0 * v 5) + (u 2 * v 3 - u 3 * v 2)] := by
  have h : ∀ a, octCross u v a = ∑ k,
      (u (factors a k).1 * v (factors a k).2 - u (factors a k).2 * v (factors a k).1) := fun a => by
    have h1 : ∀ i b, (if i ≠ b ∧ i.succ ^^^ b.succ = a.succ then
        (octSign i.succ b.succ : K) * (u i * v b) else 0) =
        ∑ k, ((if (i, b) = factors a k then u i * v b else 0) -
          if (b, i) = factors a k then u i * v b else 0) := fun i b => by
      have h2 := congrArg (fun z : ℤ => (z : K) * (u i * v b)) (octSign_eq_sum a i b)
      push_cast [ite_mul, zero_mul, Finset.sum_mul, sub_mul, one_mul] at h2
      exact h2
    simp only [octCross, h1]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨p, q⟩ := factors a k
    simp [ite_and, Finset.sum_ite_eq']
  funext a
  rw [h]
  fin_cases a <;> simp [factors, Fin.sum_univ_three] <;> ring

end Published2.Octonion
