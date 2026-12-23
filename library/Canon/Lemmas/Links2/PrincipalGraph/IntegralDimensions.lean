import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues

/-!
# Pointed graphs with integral dimensions

The principal graphs of the subfactor of a finite group and a subgroup of index `N` have the degrees
of representations as dimensions at the even vertices, and such degrees times `√N` at the odd ones.

## Main results

* `Published2.PointedGraph.perronVector_eq_of_integral`
-/

namespace Published2.PointedGraph

variable {V : Type*} [Fintype V] {G : PointedGraph V}

/-- Positive integers `n` at the vertices such that the sum over the neighbours of a vertex is its
own integer at an even vertex and `N` times it at an odd vertex give the Perron–Frobenius vector. -/
theorem perronVector_eq_of_integral (hG : G.IsConnected) {N : ℕ} (hN : 0 < N) {n : V → ℕ}
    {odd : V → Bool} (hn : ∀ v, 0 < n v) (h1 : n G.base = 1) (h0 : odd G.base = false)
    (hodd : ∀ v w, G.adj v w ≠ 0 → odd w = !odd v)
    (h : ∀ v, ∑ w, G.adj v w * n w = if odd v then N * n v else n v) :
    perronVector G hG = fun v => if odd v then n v * √N else n v := by
  have hN' : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine perronVector_eq hG (δ := √N) (fun v => ?_) (by simp [h0, h1]) fun v => ?_
  · have : (0 : ℝ) < n v := by exact_mod_cast hn v
    split_ifs <;> positivity
  · have key (w) : (G.adj v w : ℝ) * (if odd w then n w * √N else n w) =
        (G.adj v w * n w : ℕ) * if odd v then 1 else √N := by
      by_cases hw : G.adj v w = 0
      · simp [hw]
      · rw [hodd v w hw]
        cases odd v <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl fun w _ => key w, ← Finset.sum_mul, ← Nat.cast_sum, h v]
    cases odd v
    · simp [mul_comm]
    · have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
      simp only [if_true, Nat.cast_mul, mul_one]
      linear_combination -(n v : ℝ) * this

end Published2.PointedGraph
