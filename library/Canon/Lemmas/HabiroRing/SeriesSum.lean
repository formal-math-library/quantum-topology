/-
Sums in the Habiro ring of series whose terms vanish modulo the polynomials `(q)_n`.
-/
import Canon.Lemmas.HabiroRing.Basic

/-!
# Series in the Habiro ring

A sequence `x₀, x₁, …` of elements of the Habiro ring in which `xₖ` vanishes modulo `(q)_n` for
every `n ≤ k` has a sum: modulo `(q)_n` only the terms `xₖ` with `k < n` count.  The series
`∑ₖ aₖ (q)_k` of polynomials are of this kind, and so are series whose terms carry negative
powers of `q`.

* `HabiroRingB.seriesSum x hx`: the sum `∑ₖ xₖ`.
* `HabiroRingB.proj_seriesSum`, `HabiroRingB.proj_seriesSum_of_le`: its class modulo `(q)_n` is
  that of any partial sum with at least `n` terms.
* `HabiroRingB.seriesSum_eq_sum`: a series with finitely many nonzero terms has their sum as its
  sum.
-/

namespace HabiroRingB

open Polynomial

/-- The sum `∑ₖ xₖ` in the Habiro ring of a sequence of elements in which `xₖ` vanishes modulo
`(q)_n` for every `n ≤ k`: its class modulo `(q)_n` is that of the finite sum `∑_{k < n} xₖ`. -/
noncomputable def seriesSum (x : ℕ → HabiroRingB) (hx : ∀ k n, n ≤ k → proj n (x k) = 0) :
    HabiroRingB :=
  ⟨fun n => proj n (∑ k ∈ Finset.range n, x k), fun m n h => by
    rw [factor_proj h, ← Finset.sum_range_add_sum_Ico _ h, map_add,
      map_sum (proj m) _ (Finset.Ico m n),
      Finset.sum_eq_zero fun k hk => hx k m (Finset.mem_Ico.1 hk).1, add_zero]⟩

/-- The class modulo `(q)_n` of the sum of a series is that of its first `n` terms. -/
theorem proj_seriesSum (x : ℕ → HabiroRingB) (hx : ∀ k n, n ≤ k → proj n (x k) = 0) (n : ℕ) :
    proj n (seriesSum x hx) = proj n (∑ k ∈ Finset.range n, x k) :=
  rfl

/-- The class modulo `(q)_n` of the sum of a series is that of any partial sum with at least
`n` terms. -/
theorem proj_seriesSum_of_le (x : ℕ → HabiroRingB) (hx : ∀ k n, n ≤ k → proj n (x k) = 0)
    {n N : ℕ} (h : n ≤ N) :
    proj n (seriesSum x hx) = proj n (∑ k ∈ Finset.range N, x k) := by
  rw [proj_seriesSum, ← Finset.sum_range_add_sum_Ico _ h, map_add,
    map_sum (proj n) _ (Finset.Ico n N),
    Finset.sum_eq_zero fun k hk => hx k n (Finset.mem_Ico.1 hk).1, add_zero]

/-- A series whose terms vanish from the index `N` on has the finite sum of its first `N` terms
as its sum. -/
theorem seriesSum_eq_sum (x : ℕ → HabiroRingB) (hx : ∀ k n, n ≤ k → proj n (x k) = 0) (N : ℕ)
    (h : ∀ k, N ≤ k → x k = 0) : seriesSum x hx = ∑ k ∈ Finset.range N, x k := by
  refine ext fun n => ?_
  rw [proj_seriesSum_of_le x hx (le_max_left n N),
    ← Finset.sum_range_add_sum_Ico _ (le_max_right n N),
    Finset.sum_eq_zero fun k hk => h k (Finset.mem_Ico.1 hk).1, add_zero]

end HabiroRingB
