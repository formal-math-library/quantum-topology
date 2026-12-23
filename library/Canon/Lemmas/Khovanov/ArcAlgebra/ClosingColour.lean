import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Lemmas.Khovanov.ArcAlgebra.MatchingParity
import Canon.Lemmas.Tangle.CutOpenFaces
import Canon.Lemmas.Tangle.PlanarResolve

/-!
# A two-colouring of the darts that every closing pairing respects

A planar code has a checkerboard colouring of its darts.  It alternates about every crossing and
along each of the two lines of end points, and crossingless matchings join end points of different
parity, so every closing pairing exchanges the two colours, as the arcs do.

## Main results

* `KhovanovArc.exists_closing_colour`: the colouring.
* `KhovanovArc.closing_involutive`: closing pairings are involutions.
-/

open TangleB

namespace KhovanovArc

variable {m n : ℕ}

/-- A matching, on the points ordered from the left, is non-crossing. -/
theorem Matching.isNoncrossing_partner (a : Matching n) :
    NoncrossingMatching.IsNoncrossing a.partner := by
  refine ⟨a.partner_partner, a.partner_ne, fun x y h₁ h₂ h₃ => ?_⟩
  have hpos : ∀ i : Fin (2 * n), TemperleyLiebB.boundaryPos (m := 0) (Sum.inr i) =
      0 + (2 * n - 1 - i.val) := fun _ => rfl
  have hx := x.isLt
  have hy := y.isLt
  have hgx := (a.partner x).isLt
  have hgy := (a.partner y).isLt
  simp only [Fin.lt_def] at h₁ h₂ h₃
  refine a.2.2.2 (Sum.inr (a.partner y)) (Sum.inr (a.partner x)) ?_ ?_ ?_
  all_goals simp only [a.apply_inr, a.partner_partner, hpos]; omega

/-- The partners of a matching have positions of different parity. -/
theorem Matching.val_partner_parity (a : Matching n) (i : Fin (2 * n)) :
    (a.partner i).val % 2 ≠ i.val % 2 :=
  a.isNoncrossing_partner.val_apply_parity i

/-- A closing pairing is an involution. -/
theorem closing_involutive (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n)
    (c : Matching m) : Function.Involutive (closing D s a c) := by
  rintro (x | i | j)
  · exact congrArg Sum.inl (D.toRaw.smooth_involutive s x)
  · exact congrArg (Sum.inr ∘ Sum.inl) (a.partner_partner i)
  · exact congrArg (Sum.inr ∘ Sum.inr) (c.partner_partner j)

/-- An alternating colouring of a line takes different values at positions of different parity. -/
theorem apply_eq_not_of_parity {N : ℕ} (f : Fin N → Bool)
    (h : ∀ i (hi : i + 1 < N), f ⟨i + 1, hi⟩ = !f ⟨i, by omega⟩) {i j : Fin N}
    (hij : i.val % 2 ≠ j.val % 2) : f j = !f i := by
  have key : ∀ k (hk : k < N), f ⟨k, hk⟩ = xor (f ⟨0, by omega⟩) (decide (k % 2 = 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [h k hk, ih (by omega), Nat.add_mod k 1 2]
      rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [e]
  rw [show f j = _ from key j j.isLt, show f i = _ from key i i.isLt]
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one j with e' | e' <;> simp [e, e'] <;> omega

/-- The darts have a colouring that arcs and closing pairings exchange, in which opposite ends
at a crossing agree and which alternates along the two lines of end points. -/
theorem exists_closing_colour_alternating (D : PD (2 * n) (2 * m)) :
    ∃ χ : D.Dart → Bool, (∀ d, χ (D.edge d) = !χ d) ∧
      (∀ s a c d, χ (closing D s a c d) = !χ d) ∧
      (∀ k, χ (Sum.inl (k, 0)) = χ (Sum.inl (k, 2))) ∧
      (∀ i j : Fin (2 * n), i.val % 2 ≠ j.val % 2 →
        χ (Sum.inr (Sum.inl j)) = !χ (Sum.inr (Sum.inl i))) ∧
      ∀ i j : Fin (2 * m), i.val % 2 ≠ j.val % 2 →
        χ (Sum.inr (Sum.inr j)) = !χ (Sum.inr (Sum.inr i)) := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar_toRaw.exists_checkerboard
  have hrot := RawPD.checkerboard_rotPerm h1 h2
  have hbot : ∀ i j : Fin (2 * n), i.val % 2 ≠ j.val % 2 →
      χ (Sum.inr (Sum.inl j)) = !χ (Sum.inr (Sum.inl i)) := fun i j =>
    apply_eq_not_of_parity (fun i => χ (Sum.inr (Sum.inl i))) fun k hk => by
      have := hrot (Sum.inr (Sum.inl ⟨k + 1, hk⟩))
      rw [D.toRaw.rotPerm_apply_inr_inl_succ k hk] at this
      simpa using congrArg (!·) this.symm
  have htop : ∀ i j : Fin (2 * m), i.val % 2 ≠ j.val % 2 →
      χ (Sum.inr (Sum.inr j)) = !χ (Sum.inr (Sum.inr i)) := fun i j =>
    apply_eq_not_of_parity (fun j => χ (Sum.inr (Sum.inr j))) fun k hk => by
      have := hrot (Sum.inr (Sum.inr ⟨k, by omega⟩))
      rwa [D.toRaw.rotPerm_apply_inr_inr_of_lt k hk] at this
  refine ⟨χ, h2, fun s a c d => ?_, fun k => ?_, hbot, htop⟩
  · rcases d with x | i | j
    · exact RawPD.checkerboard_smooth h1 h2 s x
    · exact hbot i _ (a.val_partner_parity i).symm
    · exact htop j _ (c.val_partner_parity j).symm
  · have e1 := hrot (Sum.inl (k, 0))
    have e2 := hrot (Sum.inl (k, 1))
    rw [RawPD.rotPerm_apply_inl] at e1 e2
    simp only [zero_add, show (1 : ZMod 4) + 1 = 2 from rfl] at e1 e2
    exact (e2.trans ((congrArg (!·) e1).trans (Bool.not_not _))).symm

/-- The darts have a colouring that arcs and closing pairings exchange and in which opposite ends
at a crossing agree. -/
theorem exists_closing_colour (D : PD (2 * n) (2 * m)) :
    ∃ χ : D.Dart → Bool, (∀ d, χ (D.edge d) = !χ d) ∧
      (∀ s a c d, χ (closing D s a c d) = !χ d) ∧
      ∀ k, χ (Sum.inl (k, 0)) = χ (Sum.inl (k, 2)) :=
  let ⟨χ, h1, h2, h3, _⟩ := exists_closing_colour_alternating D
  ⟨χ, h1, h2, h3⟩

end KhovanovArc
