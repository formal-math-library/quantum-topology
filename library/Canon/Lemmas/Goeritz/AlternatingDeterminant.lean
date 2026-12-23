/-
The state sum at minus one of a connected alternating diagram.
-/
import Canon.Lemmas.Diagram.AlternatingResolve
import Canon.Lemmas.Goeritz.ResolveSignature
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# The state sum at minus one of a connected alternating diagram

The states with one circle of a connected alternating diagram all have as many `B`-smoothings,
up to a multiple of four, so their sum `Goeritz.oneCircleSum` is a power of `I` times a positive
number: the determinant of a connected alternating diagram is not zero.

## Main results

* `Goeritz.exists_pos_oneCircleSum_eq_of_isAlternating`: the sum;
* `Goeritz.oneCircleSum_ne_zero_of_isAlternating`: it does not vanish.
-/

open Diagram Function

namespace Goeritz

variable {D : PD}

/-- A smoothed diagram whose states all come from states with at least two circles has sum
zero. -/
theorem oneCircleSum_resolve_eq_zero (c : D.Crossing) (b : Bool)
    (h : ∀ s : D.State, s c = b → 2 ≤ D.numCircles s) : oneCircleSum (D.resolve c b) = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  have hs := D.insertState_self c b t
  have h2 := h _ hs
  have h3 : (D.resolve c b).numCircles t = D.numCircles (D.insertState c b t) :=
    (congrArg (D.resolve c b).numCircles (D.insertState_comp_skip c b t).symm).trans
      (D.numCircles_resolve_of_eq c b _ hs)
  rw [if_neg (by omega), mul_zero]

/-- **The sum of a connected alternating diagram.**  With `s` circles in the all-`A` state it is
`I ^ (s - 1)` times a positive number. -/
theorem exists_pos_oneCircleSum_eq_of_isAlternating (halt : D.IsAlternating)
    (hc : D.IsConnected) :
    ∃ r : ℝ, 0 < r ∧ oneCircleSum D =
      Complex.I ^ ((D.numCircles (fun _ => false) : ℤ) - 1) * (r : ℂ) := by
  induction hn : D.numCrossings using Nat.strong_induction_on generalizing D with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
  · have hE : IsEmpty D.Crossing := ⟨fun k => (h0 ▸ k : Fin 0).elim0⟩
    have h1 : ∀ s, D.numCircles s = 1 := fun s => by
      rw [LinkPoly.numCircles_of_numCrossings_eq_zero D h0]
      have h := D.isConnected_iff_numPieces_add_loops.1 hc
      rwa [D.numPieces_eq_zero_iff.2 h0, zero_add] at h
    exact ⟨1, one_pos, by simp [oneCircleSum, h1]⟩
  set c : D.Crossing := ⟨0, hpos⟩
  have hlt : ∀ b, (D.resolve c b).numCrossings < D.numCrossings := fun b => by
    have := PD.numCrossings_resolve_add_one D c b
    omega
  have hI : ∀ a : ℕ, Complex.I * Complex.I ^ ((a : ℤ) - 1) = Complex.I ^ (((a + 1 : ℕ) : ℤ) - 1) :=
    fun a => by
      rw [← zpow_one_add₀ Complex.I_ne_zero]
      congr 1
      push_cast
      ring
  by_cases hB : D.dartCircle (fun _ => true) (c, 0) = D.dartCircle (fun _ => true) (c, 2)
  · obtain ⟨hc1, hs1⟩ := halt.isConnected_resolve_true hc c (halt.dartCircle_ne_of_allTrue hB rfl)
    obtain ⟨r, hr, h⟩ := ih _ (hlt true) (halt.resolve c true) hc1 rfl
    refine ⟨r, hr, ?_⟩
    rw [oneCircleSum_eq_add c, oneCircleSum_resolve_eq_zero c false fun s hs => ?_, zero_add, h,
      ← mul_assoc, hI, hs1]
    have h2 := (D.numCircles_update_lt_iff s c hs).1.2 (halt.dartCircle_ne_of_allTrue hB hs)
    have := D.one_le_numCircles_of_crossing (update s c true) c
    omega
  obtain ⟨hc0, hs0⟩ := halt.isConnected_resolve_false hc c hB
  obtain ⟨r, hr, h⟩ := ih _ (hlt false) (halt.resolve c false) hc0 rfl
  by_cases hA : D.dartCircle (fun _ => false) (c, 0) = D.dartCircle (fun _ => false) (c, 2)
  · refine ⟨r, hr, ?_⟩
    rw [oneCircleSum_eq_add c, oneCircleSum_resolve_eq_zero c true fun s hs => ?_, mul_zero,
      add_zero, h, hs0]
    have hup : update (update s c false) c true = s := by
      rw [update_idem, ← hs, update_eq_self]
    have h2 := (D.numCircles_update_lt_iff (update s c false) c (update_self ..)).2.2
      (halt.dartCircle_eq_of_allFalse hA (update_self ..))
    rw [hup] at h2
    have := D.one_le_numCircles_of_crossing (update s c false) c
    omega
  obtain ⟨hc1, hs1⟩ := halt.isConnected_resolve_true hc c hA
  obtain ⟨r', hr', h'⟩ := ih _ (hlt true) (halt.resolve c true) hc1 rfl
  refine ⟨r + r', by positivity, ?_⟩
  rw [oneCircleSum_eq_add c, h, h', ← mul_assoc, hI, hs1, hs0]
  push_cast
  ring

/-- A connected alternating diagram has a nonzero sum at minus one. -/
theorem oneCircleSum_ne_zero_of_isAlternating (halt : D.IsAlternating) (hc : D.IsConnected) :
    oneCircleSum D ≠ 0 := by
  obtain ⟨r, hr, h⟩ := exists_pos_oneCircleSum_eq_of_isAlternating halt hc
  rw [h]
  exact mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hr.ne')

end Goeritz
