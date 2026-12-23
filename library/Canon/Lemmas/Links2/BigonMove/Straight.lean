/-
Pulling the strands straight through the two crossings of a second Reidemeister move.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Links2.BigonMove.Arcs

/-!
# The arcs of a second Reidemeister move pulled straight

The arcs `Published2.BigonMove.arcs e a b` are those of a code after the strand through `a` has been
pushed across the strand through `b`. Pulling the strands straight through the two new crossings
gives the arcs `e` back.

## Main results

* `Published2.BigonMove.straight_second`: the arcs after the second new crossing has been erased.
* `Published2.BigonMove.straight_first`: after both have been erased they are the arcs `e`, and no
  strand closes up.
-/

open Diagram Diagram.PD

namespace Published2.BigonMove

variable {n : ℕ}

/-! ### The darts of the larger code -/

/-- An old dart does not lie at the first new crossing. -/
theorem old_ne_first (d : Fin n × ZMod 4) (i : ZMod 4) : old d ≠ first n i := by
  rw [old_eq, first_eq]
  exact fun h => liftDart_ne_last _ _ (liftDart_injective h)

/-- An old dart does not lie at the second new crossing. -/
theorem old_ne_second (d : Fin n × ZMod 4) (i : ZMod 4) : old d ≠ second n i := by
  rw [old_eq, second_eq]
  exact liftDart_ne_last _ _

/-- The two new crossings are different. -/
theorem first_ne_second (i j : ZMod 4) : first n i ≠ second n j := by
  rw [first_eq, second_eq]
  exact liftDart_ne_last _ _

/-- Darts of the first new crossing are told apart by their labels. -/
theorem first_inj {i j : ZMod 4} : first n i = first n j ↔ i = j :=
  ⟨fun h => congrArg Prod.snd h, fun h => h ▸ rfl⟩

/-- Darts of the second new crossing are told apart by their labels. -/
theorem second_inj {i j : ZMod 4} : second n i = second n j ↔ i = j :=
  ⟨fun h => congrArg Prod.snd h, fun h => h ▸ rfl⟩

/-- Old darts coincide exactly if they coincide in the smaller code. -/
theorem old_inj {d d' : Fin n × ZMod 4} : old d = old d' ↔ d = d' := old_injective.eq_iff

/-! ### Pulling the strands straight -/

/-- The values of a pairing with two points cut out. -/
theorem detach_eq_ite {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ x, e (e x) = x)
    (hne : ∀ x, e x ≠ x) {a b : α} (hab : a ≠ b) (x : α) :
    detach e a b x = if x = a then b else if x = b then a else if x = e a then e b
      else if x = e b then e a else e x := by
  unfold detach
  simp only [Equiv.swap_apply_def]
  grind

variable {e : Fin n × ZMod 4 → Fin n × ZMod 4} {a b : Fin n × ZMod 4}

/-- The arcs after the strands have been pulled straight through the second new crossing, together
with the fact that neither of them closes up there. -/
theorem straight_second (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b)
    (hab' : a ≠ e b) :
    (arcs e a b (second n 0) ≠ second n 2 ∧
      detach (arcs e a b) (second n 0) (second n 2) (second n 1) ≠ second n 3) ∧
    ∀ x, detach (detach (arcs e a b) (second n 0) (second n 2)) (second n 1) (second n 3) x =
      if x = old b then first n 3 else if x = first n 3 then old b
      else if x = old (e a) then first n 2 else if x = first n 2 then old (e a)
      else if x.1 = Fin.natAdd n 1 then second n (x.2 + 2) else arcs e a b x := by
  have hA := arcs_arcs he hne hab hab'
  have hA' := arcs_ne he hne hab hab'
  have s0 : arcs e a b (second n 0) = old b := arcs_second e a b 0
  have s1 : arcs e a b (second n 1) = old (e a) := arcs_second e a b 1
  have s2 : arcs e a b (second n 2) = first n 3 := arcs_second e a b 2
  have s3 : arcs e a b (second n 3) = first n 2 := arcs_second e a b 3
  have k02 : second n 0 ≠ second n 2 := by rw [Ne, second_inj]; decide
  have k13 : second n 1 ≠ second n 3 := by rw [Ne, second_inj]; decide
  have q : ∀ x, detach (arcs e a b) (second n 0) (second n 2) x = if x = second n 0 then second n 2
      else if x = second n 2 then second n 0 else if x = old b then first n 3
      else if x = first n 3 then old b else arcs e a b x := fun x => by
    rw [detach_eq_ite hA hA' k02, s0, s2]
  have q1 : detach (arcs e a b) (second n 0) (second n 2) (second n 1) = old (e a) := by
    rw [q, s1]
    simp only [second_inj, (old_ne_second _ _).symm, (first_ne_second _ _).symm, if_false]
    rfl
  have q3 : detach (arcs e a b) (second n 0) (second n 2) (second n 3) = first n 2 := by
    rw [q, s3]
    simp only [second_inj, (old_ne_second _ _).symm, (first_ne_second _ _).symm, if_false]
    rfl
  refine ⟨⟨by rw [s0]; exact old_ne_second _ _, by rw [q1]; exact old_ne_second _ _⟩, fun x => ?_⟩
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hQ : ∀ d : Fin n × ZMod 4, (old d).1 ≠ Fin.natAdd n 1 := fun d h =>
    old_ne_second d (old d).2 (Prod.ext h rfl)
  have hP : ∀ i : ZMod 4, (first n i).1 ≠ Fin.natAdd n 1 := fun i h =>
    first_ne_second i i (Prod.ext h rfl)
  rw [detach_eq_ite (detach_detach hA _ _) (detach_ne hA' _ _) k13, q1, q3, q]
  rcases exists_cases x with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp only [old_ne_second, old_ne_first, old_inj, hQ, if_false]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2).symm fun h => hab' (by rw [h, he])
    all_goals rfl
  · simp only [(old_ne_first _ _).symm, first_ne_second, first_inj, hP, if_false]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) (by decide)
    all_goals rfl
  · simp only [(old_ne_second _ _).symm, (first_ne_second _ _).symm, second_inj, if_false]
    rw [if_pos (show (second n i).1 = Fin.natAdd n 1 from rfl)]
    rcases hi i with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact congrArg (second n) (show (0 : ZMod 4) = 2 + 2 by decide)
    · exact congrArg (second n) (show (1 : ZMod 4) = 3 + 2 by decide)

/-- The arcs after the strands have been pulled straight through both new crossings are the old
ones, and neither strand closes up. -/
theorem straight_first (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b)
    (hab' : a ≠ e b) {E : Fin (n + 2) × ZMod 4 → Fin (n + 2) × ZMod 4}
    (hE : E = detach (detach (arcs e a b) (second n 0) (second n 2)) (second n 1) (second n 3)) :
    (E (first n 0) ≠ first n 2 ∧ detach E (first n 0) (first n 2) (first n 1) ≠ first n 3) ∧
    ∀ d, detach (detach E (first n 0) (first n 2)) (first n 1) (first n 3) (old d) = old (e d) := by
  have hA := arcs_arcs he hne hab hab'
  have hA' := arcs_ne he hne hab hab'
  have hP : ∀ i : ZMod 4, (first n i).1 ≠ Fin.natAdd n 1 := fun i h =>
    first_ne_second i i (Prod.ext h rfl)
  have hQ : ∀ d : Fin n × ZMod 4, (old d).1 ≠ Fin.natAdd n 1 := fun d h =>
    old_ne_second d (old d).2 (Prod.ext h rfl)
  have q := (straight_second he hne hab hab').2
  rw [← hE] at q
  have hE1 : ∀ x, E (E x) = x := by
    rw [hE]
    exact detach_detach (detach_detach hA _ _) _ _
  have hE2 : ∀ x, E x ≠ x := by
    rw [hE]
    exact detach_ne (detach_ne hA' _ _) _ _
  have e0 : E (first n 0) = old a := by
    rw [q]
    simp only [(old_ne_first _ _).symm, first_inj, hP, if_false]
    exact arcs_first e a b 0
  have e1 : E (first n 1) = old (e b) := by
    rw [q]
    simp only [(old_ne_first _ _).symm, first_inj, hP, if_false]
    exact arcs_first e a b 1
  have e2 : E (first n 2) = old (e a) := by
    rw [q]
    simp only [(old_ne_first _ _).symm, first_inj, hP, if_false]
    rfl
  have e3 : E (first n 3) = old b := by
    rw [q]
    simp only [(old_ne_first _ _).symm, first_inj, hP, if_false]
    rfl
  have k02 : first n 0 ≠ first n 2 := by rw [Ne, first_inj]; decide
  have k13 : first n 1 ≠ first n 3 := by rw [Ne, first_inj]; decide
  have f : ∀ x, detach E (first n 0) (first n 2) x = if x = first n 0 then first n 2
      else if x = first n 2 then first n 0 else if x = old a then old (e a)
      else if x = old (e a) then old a else E x := fun x => by
    rw [detach_eq_ite hE1 hE2 k02, e0, e2]
  have f1 : detach E (first n 0) (first n 2) (first n 1) = old (e b) := by
    rw [f, e1]
    simp only [(old_ne_first _ _).symm, first_inj, if_false]
    rfl
  have f3 : detach E (first n 0) (first n 2) (first n 3) = old b := by
    rw [f, e3]
    simp only [(old_ne_first _ _).symm, first_inj, if_false]
    rfl
  refine ⟨⟨by rw [e0]; exact old_ne_first _ _, by rw [f1]; exact old_ne_first _ _⟩, fun d => ?_⟩
  rw [detach_eq_ite (detach_detach hE1 _ _) (detach_ne hE2 _ _) k13, f1, f3, f, q]
  simp only [old_ne_first, old_inj, hQ, if_false, arcs_old]
  split_ifs with h1 h2 h3 h4
  · rw [h1, he]
  · rw [h2]
  · rw [h3]
  · rw [h4, he]
  · rfl

/-- A count of the true ones among four false propositions is zero. -/
theorem sum_ite_eq_zero {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    (hp : ¬ p) (hq : ¬ q) (hr : ¬ r) (hs : ¬ s) :
    0 + (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) +
      (if s then 1 else 0) = 0 := by
  rw [if_neg hp, if_neg hq, if_neg hr, if_neg hs]

end Published2.BigonMove
