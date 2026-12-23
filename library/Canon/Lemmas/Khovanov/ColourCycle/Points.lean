/-
The permutations of the points of a diagram whose cycles are the circles of its states.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Bridge

/-!
# Points of a diagram

* `KhovanovB.ColourCycle.Points.eq_a_or_eq_b`: the points at a crossing are its two named points.
* `KhovanovB.ColourCycle.Points.perm_update`: changing a crossing to the 1-smoothing multiplies
  the permutation by the transposition of the two points at the crossing.
* `KhovanovB.ColourCycle.Points.ofInverse`: the points given by a map from the darts back to the
  points.
-/

namespace KhovanovB

namespace ColourCycle

namespace Points

open Equiv Diagram

variable {D : PD} {α : Type*}

/-- The points at a crossing are its two named points. -/
theorem eq_a_or_eq_b (Q : Points D α) {x : α} {c : D.Crossing} (h : (Q.ι x).1 = c) :
    x = Q.a c ∨ x = Q.b c := by
  obtain ⟨i, hi⟩ : ∃ i, Q.ι (Q.a c) = (c, i) := ⟨_, Prod.ext (Q.a_fst c) rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, Q.ι (Q.b c) = (c, j) := ⟨_, Prod.ext (Q.b_fst c) rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, Q.ι x = (c, k) := ⟨_, Prod.ext h rfl⟩
  have hne : i ≠ j := fun e => Q.a_ne_b c (Q.ι_injective (hi.trans (e ▸ hj.symm)))
  have h1 : ∀ p q : ZMod 4, (c, p) ∈ Set.range Q.ι → (c, q) ∈ Set.range Q.ι →
      q ≠ p + 1 ∧ p ≠ q + 1 := fun p q hp hq =>
    ⟨fun e => (Q.mem_iff_rot c p).1 (e ▸ hq) hp, fun e => (Q.mem_iff_rot c q).1 (e ▸ hp) hq⟩
  have h4 : ∀ i j k : ZMod 4, i ≠ j → (j ≠ i + 1 ∧ i ≠ j + 1) → (k ≠ i + 1 ∧ i ≠ k + 1) →
      k = i ∨ k = j := by
    decide
  rcases h4 i j k hne (h1 i j ⟨_, hi⟩ ⟨_, hj⟩) (h1 i k ⟨_, hi⟩ ⟨_, hk⟩) with rfl | rfl
  · exact Or.inl (Q.ι_injective (hk.trans hi.symm))
  · exact Or.inr (Q.ι_injective (hk.trans hj.symm))

/-- The named points at a crossing lie on opposite darts. -/
theorem exists_ι_eq (Q : Points D α) (c : D.Crossing) :
    ∃ i, Q.ι (Q.a c) = (c, i) ∧ Q.ι (Q.b c) = (c, i + 2) := by
  obtain ⟨i, hi⟩ : ∃ i, Q.ι (Q.a c) = (c, i) := ⟨_, Prod.ext (Q.a_fst c) rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, Q.ι (Q.b c) = (c, j) := ⟨_, Prod.ext (Q.b_fst c) rfl⟩
  refine ⟨i, hi, ?_⟩
  have h4 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by decide
  rcases h4 i j with rfl | rfl | rfl | rfl
  · exact absurd (Q.ι_injective (hi.trans hj.symm)) (Q.a_ne_b c)
  · exact absurd ⟨_, hi⟩ ((Q.mem_iff_rot c i).1 ⟨_, hj⟩)
  · exact hj
  · exact absurd ⟨_, hj⟩ ((Q.mem_iff_rot c j).1 ⟨_, hi⟩)

/-- Changing a crossing to the 1-smoothing multiplies the permutation by the transposition of
the two points at the crossing. -/
theorem perm_update [DecidableEq α] (Q : Points D α) {s : D.State} {c : D.Crossing}
    (h : s c = false) :
    Q.perm (Function.update s c true) = Q.perm s * swap (Q.a c) (Q.b c) := by
  obtain ⟨i, hi, hj⟩ := Q.exists_ι_eq c
  have hopp : ∀ p : ZMod 4, D.isOver (c, p + 2) = D.isOver (c, p) := fun p => by
    rw [show p + 2 = p + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have key : ∀ p : ZMod 4,
      D.smooth (Function.update s c true) (c, p) = D.smooth s (c, p + 2) := by
    intro p
    have h2 : p + 2 + 1 = p - 1 ∧ p + 2 - 1 = p + 1 := by revert p; decide
    unfold PD.smooth
    simp only [Function.update_self, h, hopp p]
    cases D.isOver (c, p)
    · simp [h2.1]
    · simp [h2.2]
  refine Equiv.ext fun x => Q.ι_injective ?_
  rw [Perm.mul_apply, Q.ι_perm, Q.ι_perm]
  congr 1
  by_cases hx : (Q.ι x).1 = c
  · rcases Q.eq_a_or_eq_b hx with rfl | rfl
    · rw [swap_apply_left, hi, hj, key]
    · rw [swap_apply_right, hi, hj, key,
        show i + 2 + 2 = i by rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]]
  · rw [swap_apply_of_ne_of_ne (fun e => hx (by rw [e]; exact Q.a_fst c))
      (fun e => hx (by rw [e]; exact Q.b_fst c))]
    unfold PD.smooth
    rw [Function.update_of_ne hx]

variable [Fintype α]

/-- Points given by a map back from the darts, whose range is one class of a parity of the
darts. -/
noncomputable def ofInverse (ι : α → D.Dart) (pinv : D.Dart → α)
    (pinv_ι : ∀ x, pinv (ι x) = x)
    (mem_iff_edge : ∀ d, ι (pinv d) = d ↔ ¬ ι (pinv (D.edge d)) = D.edge d)
    (mem_iff_rot : ∀ (c : D.Crossing) (i : ZMod 4),
      ι (pinv (c, i + 1)) = (c, i + 1) ↔ ¬ ι (pinv (c, i)) = (c, i))
    (a b : D.Crossing → α) (a_fst : ∀ c, (ι (a c)).1 = c) (b_fst : ∀ c, (ι (b c)).1 = c)
    (a_ne_b : ∀ c, a c ≠ b c) : Points D α :=
  have hinj : Function.Injective ι := Function.LeftInverse.injective pinv_ι
  have hmem : ∀ d, d ∈ Set.range ι ↔ ι (pinv d) = d := fun d =>
    ⟨by rintro ⟨x, rfl⟩; rw [pinv_ι], fun h => ⟨_, h⟩⟩
  have hstep : ∀ s x, ι (pinv (D.edge (D.smooth s (ι x)))) = D.edge (D.smooth s (ι x)) := by
    intro s x
    have h1 : ¬ ι (pinv (D.smooth s (ι x))) = D.smooth s (ι x) := by
      obtain ⟨c, i, hd⟩ : ∃ c i, ι x = (c, i) := ⟨_, _, rfl⟩
      rw [hd]
      have h0 : ι (pinv (c, i)) = (c, i) := by rw [← hd, pinv_ι]
      by_cases h : D.isOver (c, i) = s c
      · rw [show D.smooth s (c, i) = (c, i + 1) from if_pos h]
        exact fun e => (mem_iff_rot c i).1 e h0
      · rw [show D.smooth s (c, i) = (c, i - 1) from if_neg h]
        have := mem_iff_rot c (i - 1)
        rw [sub_add_cancel] at this
        exact this.1 h0
    have h2 := mem_iff_edge (D.smooth s (ι x))
    by_contra h3
    exact h1 (h2.2 h3)
  { ι := ι
    ι_injective := hinj
    mem_iff_edge := fun d => by rw [hmem, hmem]; exact mem_iff_edge d
    mem_iff_rot := fun c i => by rw [hmem, hmem]; exact mem_iff_rot c i
    a := a
    b := b
    a_fst := a_fst
    b_fst := b_fst
    a_ne_b := a_ne_b
    perm := fun s => Equiv.ofBijective (fun x => pinv (D.edge (D.smooth s (ι x))))
      (Finite.injective_iff_bijective.1 fun x y h => by
        have := congrArg ι h
        rw [hstep, hstep] at this
        exact hinj ((D.smooth_involutive s).injective
          (Function.Involutive.injective D.edge_edge this)))
    ι_perm := hstep }

end Points

end ColourCycle

end KhovanovB
