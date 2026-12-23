/-
Connected alternating diagrams have homology on two diagonals.
-/
import Canon.Lemmas.Diagram.AlternatingResolve
import Canon.Lemmas.Khovanov.Thin.NugatoryStep
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# Connected alternating diagrams have homology on two diagonals

Lee's theorem for the Khovanov bracket: if `D` is a connected alternating diagram with `s`
circles in its all-`A` state, its homology in height `i` and degree `j` vanishes, over every
commutative ring, unless `j - 2 * i` is `-s` or `2 - s`.  The proof is by induction on the number
of crossings.  At a crossing with both smoothings connected it is the long exact sequence of the
crossing; otherwise every edge at the crossing merges, or every edge splits, and one connected
smoothing decides.

## Main results

* `KhovanovB.subsingleton_bracketHomology_of_isAlternating`.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R]

/-- The homology of one round circle is on the diagonals `1` and `-1`. -/
theorem subsingleton_bracketHomology_of_circle {D : PD} (h0 : D.numCrossings = 0)
    (h1 : D.loops = 1) (i j : ℤ) (hp : j - 2 * i ≠ 1) (hn : j - 2 * i ≠ -1) :
    Subsingleton (bracketHomology R D i j) := by
  refine subsingleton_bracketHomology_of_degrees R D i j fun x ⟨hi, hj⟩ => ?_
  have := x.height_le
  have := x.height_nonneg
  have hcard : Fintype.card (D.Circle x.state) = 1 := by
    rw [PD.card_circle, LinkPoly.numCircles_of_numCrossings_eq_zero D h0, h1]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (D.Circle x.state))) (p := fun C => x.label C = false)
  simp only [Bool.not_eq_false, Finset.card_univ, hcard] at hsum
  unfold EnhancedState.qDegree at hj
  omega

/-- **Lee's theorem for the bracket.**  A connected alternating diagram has bracket homology on
two diagonals, which the number of circles of its all-`A` state determines. -/
theorem subsingleton_bracketHomology_of_isAlternating {D : PD} (halt : D.IsAlternating)
    (hc : D.IsConnected) (i j : ℤ)
    (h₁ : j - 2 * i ≠ -(D.numCircles (fun _ => false) : ℤ))
    (h₂ : j - 2 * i ≠ 2 - (D.numCircles (fun _ => false) : ℤ)) :
    Subsingleton (bracketHomology R D i j) := by
  induction hn : D.numCrossings using Nat.strong_induction_on generalizing D i j with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
  · have hl : D.loops = 1 := by
      have h := D.isConnected_iff_numPieces_add_loops.1 hc
      rw [D.numPieces_eq_zero_iff.2 h0, zero_add] at h
      exact h
    rw [LinkPoly.numCircles_of_numCrossings_eq_zero D h0, hl] at h₁ h₂
    exact subsingleton_bracketHomology_of_circle R h0 hl i j (by omega) (by omega)
  set c : D.Crossing := ⟨0, hpos⟩
  have hlt : ∀ b, (D.resolve c b).numCrossings < D.numCrossings := fun b => by
    have := PD.numCrossings_resolve_add_one D c b
    omega
  by_cases hB : D.dartCircle (fun _ => true) (c, 0) = D.dartCircle (fun _ => true) (c, 2)
  · obtain ⟨hc1, hs1⟩ := halt.isConnected_resolve_true hc c (halt.dartCircle_ne_of_allTrue hB rfl)
    refine subsingleton_bracketHomology_of_forall_merge c
      (fun s hs => halt.dartCircle_ne_of_allTrue hB hs)
      (a := 1 - (D.numCircles (fun _ => false) : ℤ)) (fun i' j' h h' => ?_) i j (by omega)
      (by omega)
    exact ih _ (hlt true) (halt.resolve c true) hc1 i' j' (by omega) (by omega) rfl
  obtain ⟨hc0, hs0⟩ := halt.isConnected_resolve_false hc c hB
  by_cases hA : D.dartCircle (fun _ => false) (c, 0) = D.dartCircle (fun _ => false) (c, 2)
  · refine subsingleton_bracketHomology_of_forall_split c
      (fun s hs => halt.dartCircle_eq_of_allFalse hA hs)
      (a := 1 - (D.numCircles (fun _ => false) : ℤ)) (fun i' j' h h' => ?_) i j (by omega)
      (by omega)
    exact ih _ (hlt false) (halt.resolve c false) hc0 i' j' (by omega) (by omega) rfl
  obtain ⟨hc1, hs1⟩ := halt.isConnected_resolve_true hc c hA
  exact subsingleton_bracketHomology_of_resolve c i j
    (ih _ (hlt false) (halt.resolve c false) hc0 i j (by omega) (by omega) rfl)
    (ih _ (hlt true) (halt.resolve c true) hc1 (i - 1) (j - 1) (by omega) (by omega) rfl)

end KhovanovB
