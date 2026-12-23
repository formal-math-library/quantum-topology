/-
Cancellation for the connected sum of series of chord diagrams with support a circle.
-/
import Canon.Lemmas.Jacobi.SupportConnSumLaws

/-!
# Cancelling a series that begins with the empty diagram

For series of chord diagrams with support a circle, multiplied term by term with the connected
sum `Jacobi.SupportSpace.connSumAlong`, a series whose term of degree zero is the empty diagram
can be cancelled on the left: only the unit law of the connected sum is used.

* `Jacobi.SupportSpace.eq_of_sum_connSumAlong_eq`: if the products of `z` with `y` and with `y'`
  have the same term in every degree, and `z` begins with the empty diagram, then `y = y'`.
-/

namespace Jacobi

namespace SupportSpace

open Finset

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- A series of chord diagrams with support a circle that begins with the empty diagram can be
cancelled: if in every degree `n` the connected sums of the terms of `z` with the terms of `y` of
complementary degrees add up to the same element as those with the terms of `y'`, then `y` and
`y'` have the same terms. -/
theorem eq_of_sum_connSumAlong_eq {z y y' : ℕ → SupportSpace k (fun _ : Unit => true)}
    (hz : z 0 = of k (fun _ : Unit => true) (ListedDiagram.empty Unit))
    (h : ∀ n, ∑ p ∈ antidiagonal n, forgetUnit k (fun _ : Unit => true)
          (connSumAlong k (fun _ : Unit => true) () () (z p.1) (y p.2))
        = ∑ p ∈ antidiagonal n, forgetUnit k (fun _ : Unit => true)
          (connSumAlong k (fun _ : Unit => true) () () (z p.1) (y' p.2))) :
    y = y' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hmem : ((0, n) : ℕ × ℕ) ∈ antidiagonal n := by
      rw [mem_antidiagonal, Nat.zero_add]
    have hn := h n
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem] at hn
    have hrest : ∑ p ∈ (antidiagonal n).erase (0, n), forgetUnit k (fun _ : Unit => true)
          (connSumAlong k (fun _ : Unit => true) () () (z p.1) (y p.2))
        = ∑ p ∈ (antidiagonal n).erase (0, n), forgetUnit k (fun _ : Unit => true)
          (connSumAlong k (fun _ : Unit => true) () () (z p.1) (y' p.2)) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hne, hp⟩ := mem_erase.1 hp
      have hsum : p.1 + p.2 = n := mem_antidiagonal.1 hp
      have hlt : p.2 < n := by
        rcases Nat.eq_zero_or_pos p.1 with h0 | h0
        · exact absurd (Prod.ext h0 (by simp only; omega)) hne
        · omega
      rw [ih p.2 hlt]
    rw [hrest] at hn
    have h0 := add_right_cancel hn
    rw [hz, forgetUnit_connSumAlong_empty, forgetUnit_connSumAlong_empty] at h0
    exact h0

end SupportSpace

end Jacobi
