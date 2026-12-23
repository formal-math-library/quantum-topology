/-
Ladybug configurations in the cube of resolutions of a planar diagram code: the circles of the
four states of the square.
-/
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# The square of a ladybug configuration

Let `D` be a planar code, `s` a state and `a`, `b` two crossings with the `0`-smoothing in `s`
such that all darts at `a` and `b` lie on one circle of `s`, and the darts `(b, 0)` and `(b, 2)`
lie on different circles once the smoothing at `a` is changed.  This file describes the circles
of the states `s`, `s + a`, `s + b` and `s + a + b` near the two crossings:

* the condition is symmetric in the two crossings (`KhovanovB.LadybugFace.ne_swap`);
* the number of circles goes up by one and comes back (`KhovanovB.LadybugFace.card_circle`);
* the two darts at `a` that the smoothing of `s` joins to their counterclockwise neighbours lie
  on different circles of `s + a` and on different circles of `s + b`, and every circle of these
  states through `a` or `b` passes through one of them.

The hypotheses are spelled out on the circles through darts, so that the file does not depend on
the definition of ladybug configurations.
-/

namespace KhovanovB

namespace LadybugFace

open Diagram

variable {D : Diagram.PD}

/-- Every dart at a crossing lies on the circle through the dart `0` or on the circle through the
dart `2` of that crossing, whatever the state. -/
theorem dartCircle_eq_or (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.dartCircle s (c, i) = D.dartCircle s (c, 0) ∨
      D.dartCircle s (c, i) = D.dartCircle s (c, 2) := by
  have h := D.dartCircle_smooth s (c, i)
  have key : ∀ j : ZMod 4, j = 0 ∨ j = 2 ∨ ((j + 1 = 0 ∨ j + 1 = 2) ∧ (j - 1 = 0 ∨ j - 1 = 2)) := by
    decide
  rcases key i with rfl | rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · unfold PD.smooth at h
    split_ifs at h
    · rcases h1 with h1 | h1
      · rw [h1] at h; exact Or.inl h.symm
      · rw [h1] at h; exact Or.inr h.symm
    · rcases h2 with h2 | h2
      · rw [h2] at h; exact Or.inl h.symm
      · rw [h2] at h; exact Or.inr h.symm

/-- Merge or split, read on the circles through darts. -/
theorem merge_or_split (h : D.IsPlanar) (s : D.State) (c : D.Crossing) (hs : s c = false) :
    (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2) ∧
        ∀ x y, D.dartCircle (Function.update s c true) x =
            D.dartCircle (Function.update s c true) y ↔
          D.dartCircle s x = D.dartCircle s y ∨
            ((D.dartCircle s x = D.dartCircle s (c, 0) ∨
                D.dartCircle s x = D.dartCircle s (c, 2)) ∧
              (D.dartCircle s y = D.dartCircle s (c, 0) ∨
                D.dartCircle s y = D.dartCircle s (c, 2)))) ∨
      (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2) ∧
        ∀ x y, D.dartCircle s x = D.dartCircle s y ↔
          D.dartCircle (Function.update s c true) x =
              D.dartCircle (Function.update s c true) y ∨
            ((D.dartCircle (Function.update s c true) x =
                  D.dartCircle (Function.update s c true) (c, 0) ∨
                D.dartCircle (Function.update s c true) x =
                  D.dartCircle (Function.update s c true) (c, 2)) ∧
              (D.dartCircle (Function.update s c true) y =
                  D.dartCircle (Function.update s c true) (c, 0) ∨
                D.dartCircle (Function.update s c true) y =
                  D.dartCircle (Function.update s c true) (c, 2)))) := by
  simpa only [ne_eq, PD.dartCircle_eq_iff] using h.circleRel_merge_or_split s c hs

/-- The smoothing of a state joins a dart to its counterclockwise neighbour exactly when the
over or under label of the dart agrees with the bit of the state at its crossing. -/
theorem smooth_eq_succ_iff (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.smooth s (c, i) = (c, i + 1) ↔ D.isOver (c, i) = s c := by
  unfold PD.smooth
  constructor
  · intro h
    by_contra hne
    rw [if_neg hne] at h
    have h' : i - 1 = i + 1 := congrArg Prod.snd h
    have key : ∀ j : ZMod 4, j - 1 ≠ j + 1 := by decide
    exact key i h'
  · intro h
    rw [if_pos h]

/-- The smoothing of a state joins a dart to its clockwise neighbour exactly when the over or
under label of the dart differs from the bit of the state at its crossing. -/
theorem smooth_eq_pred_iff (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.smooth s (c, i) = (c, i - 1) ↔ D.isOver (c, i) ≠ s c := by
  unfold PD.smooth
  constructor
  · intro h hne
    rw [if_pos hne] at h
    have h' : i + 1 = i - 1 := congrArg Prod.snd h
    have key : ∀ j : ZMod 4, j + 1 ≠ j - 1 := by decide
    exact key i h'
  · intro h
    rw [if_neg h]

/-- Opposite darts of a crossing carry the same over or under label. -/
theorem isOver_add_two (D : Diagram.PD) (c : D.Crossing) (i : ZMod 4) :
    D.isOver (c, i + 2) = D.isOver (c, i) := by
  have h1 := D.isOver_rot c i
  have h2 := D.isOver_rot c (i + 1)
  have e : i + 1 + 1 = i + 2 := by ring
  rw [e] at h2
  rw [h2, h1, Bool.not_not]

/-- If the circles of a state through the darts `0` and `2` of a crossing differ, then so do the
circles through any two opposite darts of the crossing. -/
theorem dartCircle_ne_opp {t : D.State} {c : D.Crossing}
    (hc : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2)) (i : ZMod 4) :
    D.dartCircle t (c, i) ≠ D.dartCircle t (c, i + 2) := by
  have key : ∀ j : ZMod 4, (j = 0 ∨ j = 2) ∨ (j + 1 = 0 ∨ j + 1 = 2) := by decide
  -- reduce to an even index
  have even : ∀ j : ZMod 4, (j = 0 ∨ j = 2) →
      D.dartCircle t (c, j) ≠ D.dartCircle t (c, j + 2) := by
    rintro j (rfl | rfl)
    · exact hc
    · exact hc.symm
  rcases key i with h | h
  · exact even i h
  · -- `i` is odd: move to the smoothing partners
    have h1 := D.dartCircle_smooth t (c, i)
    have h2 := D.dartCircle_smooth t (c, i + 2)
    by_cases ho : D.isOver (c, i) = t c
    · have e1 : D.smooth t (c, i) = (c, i + 1) := (smooth_eq_succ_iff t c i).2 ho
      have e2 : D.smooth t (c, i + 2) = (c, i + 2 + 1) :=
        (smooth_eq_succ_iff t c (i + 2)).2 (by rw [isOver_add_two]; exact ho)
      rw [e1] at h1
      rw [e2] at h2
      rw [← h1, ← h2]
      have e3 : i + 2 + 1 = i + 1 + 2 := by ring
      rw [e3]
      exact even (i + 1) h
    · have e1 : D.smooth t (c, i) = (c, i - 1) := (smooth_eq_pred_iff t c i).2 ho
      have e2 : D.smooth t (c, i + 2) = (c, i + 2 - 1) :=
        (smooth_eq_pred_iff t c (i + 2)).2 (by rw [isOver_add_two]; exact ho)
      rw [e1] at h1
      rw [e2] at h2
      rw [← h1, ← h2]
      have e3 : i + 2 - 1 = i - 1 + 2 := by ring
      rw [e3]
      have key' : ∀ j : ZMod 4, (j + 1 = 0 ∨ j + 1 = 2) → (j - 1 = 0 ∨ j - 1 = 2) := by decide
      exact even (i - 1) (key' i h)

section Face

variable (h : D.IsPlanar) {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (hsa : s a = false)
  (hsb : s b = false) (hZ : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
  (hne : D.dartCircle (Function.update s a true) (b, 0) ≠
    D.dartCircle (Function.update s a true) (b, 2))

include h hsa hZ in
/-- In a ladybug configuration the surgery at the first crossing cuts the circle in two. -/
theorem split_fst : D.dartCircle (Function.update s a true) (a, 0) ≠
    D.dartCircle (Function.update s a true) (a, 2) := by
  rcases merge_or_split h s a hsa with ⟨k1, -, -⟩ | ⟨-, k2, -⟩
  · exact absurd ((hZ 0 0).trans (hZ 2 0).symm) k1
  · exact k2

include h hab hsa hsb hZ hne in
/-- In a ladybug configuration of a planar code the roles of the two crossings may be exchanged:
the surgery at the second crossing separates the two strands at the first. -/
theorem ne_swap : D.dartCircle (Function.update s b true) (a, 0) ≠
    D.dartCircle (Function.update s b true) (a, 2) := by
  have hsab : Function.update s a true b = false := by
    rw [Function.update_of_ne hab.symm]; exact hsb
  have hsba : Function.update s b true a = false := by
    rw [Function.update_of_ne hab]; exact hsa
  have c1 := PlanarCube.card_circle_update h s a hsa
  have c2 := PlanarCube.card_circle_update h (Function.update s a true) b hsab
  have c3 := PlanarCube.card_circle_update h s b hsb
  have c4 := PlanarCube.card_circle_update h (Function.update s b true) a hsba
  rw [Function.update_comm hab] at c2
  simp only [PD.circleOf_edgeOf] at c1 c2 c3 c4
  have e1 : D.dartCircle s (a, 0) = D.dartCircle s (a, 2) := (hZ 0 0).trans (hZ 2 0).symm
  have e3 : D.dartCircle s (b, 0) = D.dartCircle s (b, 2) := (hZ 0 0).symm.trans (hZ 0 2)
  rcases c4 with ⟨k, -⟩ | ⟨-, k4⟩
  · exact k
  · exfalso
    rcases c1 with ⟨k, -⟩ | ⟨-, k1⟩
    · exact k e1
    rcases c2 with ⟨-, k2⟩ | ⟨k, -⟩
    swap
    · exact hne k
    rcases c3 with ⟨k, -⟩ | ⟨-, k3⟩
    · exact k e3
    omega

include h hab hsa hsb hZ hne in
/-- In a ladybug configuration of a planar code the number of circles goes up by one under the
surgery at one crossing and comes back under the surgery at both. -/
theorem card_circle :
    Fintype.card (D.Circle (Function.update s a true)) = Fintype.card (D.Circle s) + 1 ∧
      Fintype.card (D.Circle (Function.update (Function.update s a true) b true)) =
        Fintype.card (D.Circle s) := by
  have hsab : Function.update s a true b = false := by
    rw [Function.update_of_ne hab.symm]; exact hsb
  have c1 := PlanarCube.card_circle_update h s a hsa
  have c2 := PlanarCube.card_circle_update h (Function.update s a true) b hsab
  simp only [PD.circleOf_edgeOf] at c1 c2
  have e1 : D.dartCircle s (a, 0) = D.dartCircle s (a, 2) := (hZ 0 0).trans (hZ 2 0).symm
  rcases c1 with ⟨k, -⟩ | ⟨-, k1⟩
  · exact absurd e1 k
  rcases c2 with ⟨-, k2⟩ | ⟨k, -⟩
  · exact ⟨k1, by omega⟩
  · exact absurd k hne

include hsa in
/-- Two darts of the first crossing that the smoothing joins to their counterclockwise
neighbours are equal or opposite. -/
theorem right_eq_or {i j : ZMod 4} (hi : D.smooth s (a, i) = (a, i + 1))
    (hj : D.smooth s (a, j) = (a, j + 1)) : j = i ∨ j = i + 2 := by
  rw [smooth_eq_succ_iff] at hi hj
  have key : ∀ i j : ZMod 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 2 + 1 := by decide
  rcases key i j with e | e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exfalso
    rw [e, D.isOver_rot, hi, hsa] at hj
    exact absurd hj (by decide)
  · exfalso
    rw [e, D.isOver_rot, isOver_add_two, hi, hsa] at hj
    exact absurd hj (by decide)

include h hsa hZ in
/-- The two arcs of the right pair lie on different circles after the surgery at the first
crossing. -/
theorem right_inj_fst {i j : ZMod 4} (hi : D.smooth s (a, i) = (a, i + 1))
    (hj : D.smooth s (a, j) = (a, j + 1))
    (e : D.dartCircle (Function.update s a true) (a, i) =
      D.dartCircle (Function.update s a true) (a, j)) : i = j := by
  rcases right_eq_or hsa hi hj with rfl | rfl
  · rfl
  · exact absurd e (dartCircle_ne_opp (split_fst h hsa hZ) i)

include h hab hsa hsb hZ hne in
/-- The two arcs of the right pair lie on different circles after the surgery at the second
crossing. -/
theorem right_inj_snd {i j : ZMod 4} (hi : D.smooth s (a, i) = (a, i + 1))
    (hj : D.smooth s (a, j) = (a, j + 1))
    (e : D.dartCircle (Function.update s b true) (a, i) =
      D.dartCircle (Function.update s b true) (a, j)) : i = j := by
  rcases right_eq_or hsa hi hj with rfl | rfl
  · rfl
  · exact absurd e (dartCircle_ne_opp (ne_swap h hab hsa hsb hZ hne) i)

include hsa in
/-- After the surgery at the first crossing every circle through that crossing contains an arc
of the right pair. -/
theorem exists_right_fst (i : ZMod 4) : ∃ j : ZMod 4, D.smooth s (a, j) = (a, j + 1) ∧
    D.dartCircle (Function.update s a true) (a, i) =
      D.dartCircle (Function.update s a true) (a, j) := by
  by_cases ho : D.isOver (a, i) = s a
  · exact ⟨i, (smooth_eq_succ_iff s a i).2 ho, rfl⟩
  · have ho' : D.isOver (a, i + 1) = s a := by
      rw [D.isOver_rot, hsa]
      rw [hsa] at ho
      revert ho
      cases D.isOver (a, i) <;> simp
    refine ⟨i + 1, (smooth_eq_succ_iff s a (i + 1)).2 ho', ?_⟩
    have e : D.smooth (Function.update s a true) (a, i + 1) = (a, i + 1 - 1) := by
      rw [smooth_eq_pred_iff, Function.update_self, ho', hsa]
      decide
    have h1 := D.dartCircle_smooth (Function.update s a true) (a, i + 1)
    rw [e, add_sub_cancel_right] at h1
    exact h1

include hab hsa in
/-- After the surgery at the second crossing every circle through the first crossing contains an
arc of the right pair. -/
theorem exists_right_snd_aux (i : ZMod 4) : ∃ r : ZMod 4, D.smooth s (a, r) = (a, r + 1) ∧
    D.dartCircle (Function.update s b true) (a, i) =
      D.dartCircle (Function.update s b true) (a, r) := by
  by_cases ho : D.isOver (a, i) = s a
  · exact ⟨i, (smooth_eq_succ_iff s a i).2 ho, rfl⟩
  · have ho' : D.isOver (a, i - 1) = s a := by
      rw [D.isOver_sub_one, hsa]
      rw [hsa] at ho
      revert ho
      cases D.isOver (a, i) <;> simp
    refine ⟨i - 1, (smooth_eq_succ_iff s a (i - 1)).2 ho', ?_⟩
    have e : D.smooth (Function.update s b true) (a, i - 1) = (a, i - 1 + 1) := by
      rw [smooth_eq_succ_iff, Function.update_of_ne hab, ho']
    have h1 := D.dartCircle_smooth (Function.update s b true) (a, i - 1)
    rw [e, sub_add_cancel] at h1
    exact h1

include h hab hsa hsb hZ hne in
/-- After the surgery at the second crossing the circles through the first crossing pass through
the second crossing. -/
theorem through_snd (i : ZMod 4) : ∃ j : ZMod 4,
    D.dartCircle (Function.update s b true) (a, i) =
      D.dartCircle (Function.update s b true) (b, j) := by
  have hA := ne_swap h hab hsa hsb hZ hne
  rcases merge_or_split h s b hsb with ⟨k1, -, -⟩ | ⟨-, -, k3⟩
  · exact absurd ((hZ 0 0).symm.trans (hZ 0 2)) k1
  · have h02 := (k3 (a, 0) (a, 2)).1 ((hZ 0 0).trans (hZ 2 0).symm)
    rcases h02 with h02 | ⟨hx, hy⟩
    · exact absurd h02 hA
    · rcases dartCircle_eq_or (Function.update s b true) a i with hi | hi
      · rcases hx with hx | hx
        · exact ⟨0, hi.trans hx⟩
        · exact ⟨2, hi.trans hx⟩
      · rcases hy with hy | hy
        · exact ⟨0, hi.trans hy⟩
        · exact ⟨2, hi.trans hy⟩

include h hab hsa hsb hZ hne in
/-- After the surgery at the second crossing every circle through that crossing contains an arc
of the right pair, which is located from the first crossing. -/
theorem exists_right_snd (j : ZMod 4) : ∃ r : ZMod 4, D.smooth s (a, r) = (a, r + 1) ∧
    D.dartCircle (Function.update s b true) (b, j) =
      D.dartCircle (Function.update s b true) (a, r) := by
  have hA := ne_swap h hab hsa hsb hZ hne
  have key : ∃ e : ZMod 4, D.dartCircle (Function.update s b true) (b, j) =
      D.dartCircle (Function.update s b true) (a, e) := by
    rcases merge_or_split h s b hsb with ⟨k1, -, -⟩ | ⟨-, k2, k3⟩
    · exact absurd ((hZ 0 0).symm.trans (hZ 0 2)) k1
    · have h02 := (k3 (a, 0) (a, 2)).1 ((hZ 0 0).trans (hZ 2 0).symm)
      rcases h02 with h02 | ⟨hx, hy⟩
      · exact absurd h02 hA
      · rcases dartCircle_eq_or (Function.update s b true) b j with hj | hj
        · rcases hx with hx | hx
          · exact ⟨0, hj.trans hx.symm⟩
          · rcases hy with hy | hy
            · exact ⟨2, hj.trans hy.symm⟩
            · exact absurd (hx.trans hy.symm) hA
        · rcases hx with hx | hx
          · rcases hy with hy | hy
            · exact absurd (hx.trans hy.symm) hA
            · exact ⟨2, hj.trans hy.symm⟩
          · exact ⟨0, hj.trans hx.symm⟩
  obtain ⟨e, he⟩ := key
  obtain ⟨r, hr, hr'⟩ := exists_right_snd_aux (b := b) hab hsa e
  exact ⟨r, hr, he.trans hr'⟩

end Face

end LadybugFace

end KhovanovB
