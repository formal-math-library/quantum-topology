/-
The left pair of a ladybug configuration of a planar diagram code.
-/
import Canon.Lemmas.Khovanov.LadybugPlanar

/-!
# The left pair of a ladybug configuration

Let `a` and `b` be two crossings of a planar code `D` that form a ladybug configuration in the
state `s`.  At the crossing `a` the smoothing of `s` joins the two darts of the undercrossing
strand to their counterclockwise neighbours and the two darts of the overcrossing strand to
their clockwise neighbours; the first two darts lie on the arcs of the right pair, the other two
on the arcs of the left pair.  Two circles are matched from `a` by a pair when one dart of the
pair at `a` lies on both.

* `KhovanovB.LadybugFace.left_iff_right_add_two`: the left pair matches the circle through one
  dart of the right pair after the surgery at `a` with the circle through the opposite dart after
  the surgery at `b`.
* `KhovanovB.LadybugFace.left_iff_not_right`: the circles matched by the left pair are the
  circles through the two crossings that the right pair does not match, so that the two pairs
  give the two bijections between the circles of the two intermediate states.
* `KhovanovB.LadybugFace.left_inj_fst`, `left_inj_snd`, `exists_left_fst`, `exists_left_snd`:
  the matching of the left pair is a bijection between the circles through the crossings.
* `KhovanovB.LadybugFace.left_symm`: the matching of the left pair does not depend on the
  crossing from which the pair is located.
* `KhovanovB.LadybugFace.dartCircle_over_iff`: the arcs at over darts of `a` and of `b` lie on one
  circle after the surgery at `a` exactly when they do after the surgery at `b`.

As in `Canon.Lemmas.Khovanov.LadybugFace`, the configuration and the matchings are given by
their clauses, so that the file does not depend on their definitions.
-/

namespace KhovanovB

namespace LadybugFace

open Diagram

variable {D : Diagram.PD}

section Darts

variable {s : D.State} {a b : D.Crossing}

/-- A dart that the smoothing joins to its clockwise neighbour is the counterclockwise neighbour
of a dart that the smoothing joins to its counterclockwise neighbour. -/
theorem smooth_sub_one {i : ZMod 4} (hi : D.smooth s (a, i) = (a, i - 1)) :
    D.smooth s (a, i - 1) = (a, i - 1 + 1) := by
  have h := D.smooth_involutive s (a, i)
  rw [hi] at h
  rw [h, sub_add_cancel]

/-- A dart that the smoothing joins to its counterclockwise neighbour is the clockwise neighbour
of a dart that the smoothing joins to its clockwise neighbour. -/
theorem smooth_add_one {j : ZMod 4} (hj : D.smooth s (a, j) = (a, j + 1)) :
    D.smooth s (a, j + 1) = (a, j + 1 - 1) := by
  have h := D.smooth_involutive s (a, j)
  rw [hj] at h
  rw [h, add_sub_cancel_right]

/-- The dart opposite to one that the smoothing joins to its counterclockwise neighbour is
joined to its counterclockwise neighbour too. -/
theorem smooth_add_two {j : ZMod 4} (hj : D.smooth s (a, j) = (a, j + 1)) :
    D.smooth s (a, j + 2) = (a, j + 2 + 1) := by
  rw [smooth_eq_succ_iff] at hj ⊢
  rw [isOver_add_two]
  exact hj

/-- After the surgery at a crossing with the `0`-smoothing, a dart of the overcrossing strand
lies on the circle through its counterclockwise neighbour. -/
theorem dartCircle_update_self_of_pred (hsa : s a = false) {i : ZMod 4}
    (hi : D.smooth s (a, i) = (a, i - 1)) :
    D.dartCircle (Function.update s a true) (a, i) =
      D.dartCircle (Function.update s a true) (a, i + 1) := by
  have ho : D.isOver (a, i) = true := by
    have h := (smooth_eq_pred_iff s a i).1 hi
    rw [hsa] at h
    revert h
    cases D.isOver (a, i) <;> simp
  have e : D.smooth (Function.update s a true) (a, i) = (a, i + 1) := by
    rw [smooth_eq_succ_iff, Function.update_self, ho]
  have h1 := D.dartCircle_smooth (Function.update s a true) (a, i)
  rw [e] at h1
  exact h1.symm

/-- After the surgery at another crossing, a dart that the smoothing joins to its clockwise
neighbour still lies on the circle through that neighbour. -/
theorem dartCircle_update_of_ne_of_pred (hab : a ≠ b) {i : ZMod 4}
    (hi : D.smooth s (a, i) = (a, i - 1)) :
    D.dartCircle (Function.update s b true) (a, i) =
      D.dartCircle (Function.update s b true) (a, i - 1) := by
  have e : D.smooth (Function.update s b true) (a, i) = (a, i - 1) := by
    rw [smooth_eq_pred_iff, Function.update_of_ne hab]
    exact (smooth_eq_pred_iff s a i).1 hi
  have h1 := D.dartCircle_smooth (Function.update s b true) (a, i)
  rw [e] at h1
  exact h1.symm

/-- **The left pair through the right pair.**  Two circles contain one and the same dart at `a`
that the smoothing joins to its clockwise neighbour exactly when, for a dart `(a, j)` that the
smoothing joins to its counterclockwise neighbour, the first is the circle through the opposite
dart `(a, j + 2)` after the surgery at `a` and the second is the circle through `(a, j)` after
the surgery at `b`. -/
theorem left_iff_right_add_two (hab : a ≠ b) (hsa : s a = false)
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    (∃ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ∧
        Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
        Z₂ = D.dartCircle (Function.update s b true) (a, i)) ↔
      ∃ j : ZMod 4, D.smooth s (a, j) = (a, j + 1) ∧
        Z₁ = D.dartCircle (Function.update s a true) (a, j + 2) ∧
        Z₂ = D.dartCircle (Function.update s b true) (a, j) := by
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    refine ⟨i - 1, smooth_sub_one hi, ?_, dartCircle_update_of_ne_of_pred hab hi⟩
    rw [dartCircle_update_self_of_pred hsa hi]
    congr 2
    ring
  · rintro ⟨j, hj, rfl, rfl⟩
    have hi := smooth_add_one hj
    refine ⟨j + 1, hi, ?_, ?_⟩
    · rw [dartCircle_update_self_of_pred hsa hi]
      congr 2
      ring
    · rw [dartCircle_update_of_ne_of_pred hab hi, add_sub_cancel_right]

/-- Two darts of a crossing that the smoothing joins to their clockwise neighbours are equal or
opposite. -/
theorem left_eq_or (hsa : s a = false) {i j : ZMod 4} (hi : D.smooth s (a, i) = (a, i - 1))
    (hj : D.smooth s (a, j) = (a, j - 1)) : j = i ∨ j = i + 2 := by
  have key : ∀ i j : ZMod 4, (j - 1 = i - 1 → j = i) ∧ (j - 1 = i - 1 + 2 → j = i + 2) := by
    decide
  rcases right_eq_or hsa (smooth_sub_one hi) (smooth_sub_one hj) with e | e
  · exact Or.inl ((key i j).1 e)
  · exact Or.inr ((key i j).2 e)

end Darts

section Face

variable (h : D.IsPlanar) {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (hsa : s a = false)
  (hsb : s b = false) (hZ : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
  (hne : D.dartCircle (Function.update s a true) (b, 0) ≠
    D.dartCircle (Function.update s a true) (b, 2))

include h hab hsa hsb hZ hne in
/-- In a ladybug configuration of a planar code no two circles are matched by both pairs. -/
theorem not_right_and_left {Z₁ : D.Circle (Function.update s a true)}
    {Z₂ : D.Circle (Function.update s b true)}
    (hr : ∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
      Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
      Z₂ = D.dartCircle (Function.update s b true) (a, i))
    (hl : ∃ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ∧
      Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
      Z₂ = D.dartCircle (Function.update s b true) (a, i)) : False := by
  obtain ⟨i, hi, rfl, rfl⟩ := hr
  obtain ⟨j, hj, e1, e2⟩ := (left_iff_right_add_two hab hsa _ _).1 hl
  have hij : i = j := right_inj_snd h hab hsa hsb hZ hne hi hj e2
  subst hij
  exact dartCircle_ne_opp (split_fst h hsa hZ) i e1

include h hab hsa hsb hZ hne in
/-- In a ladybug configuration of a planar code a circle through the first crossing after the
surgery there and a circle through the second crossing after the surgery there are matched by
the right pair or by the left pair. -/
theorem right_or_left (i j : ZMod 4) :
    (∃ r : ZMod 4, D.smooth s (a, r) = (a, r + 1) ∧
        D.dartCircle (Function.update s a true) (a, i) =
          D.dartCircle (Function.update s a true) (a, r) ∧
        D.dartCircle (Function.update s b true) (b, j) =
          D.dartCircle (Function.update s b true) (a, r)) ∨
      ∃ r : ZMod 4, D.smooth s (a, r) = (a, r - 1) ∧
        D.dartCircle (Function.update s a true) (a, i) =
          D.dartCircle (Function.update s a true) (a, r) ∧
        D.dartCircle (Function.update s b true) (b, j) =
          D.dartCircle (Function.update s b true) (a, r) := by
  obtain ⟨r, hr, e⟩ := exists_right_fst hsa i
  obtain ⟨r', hr', e'⟩ := exists_right_snd h hab hsa hsb hZ hne j
  rcases right_eq_or hsa hr hr' with rfl | rfl
  · exact Or.inl ⟨r', hr, e, e'⟩
  · refine Or.inr ((left_iff_right_add_two hab hsa _ _).2 ⟨r + 2, hr', ?_, e'⟩)
    have key : ∀ k : ZMod 4, k + 2 + 2 = k := by decide
    rw [e, key]

include h hsa hZ in
/-- The two arcs of the left pair lie on different circles after the surgery at the first
crossing. -/
theorem left_inj_fst {i j : ZMod 4} (hi : D.smooth s (a, i) = (a, i - 1))
    (hj : D.smooth s (a, j) = (a, j - 1))
    (e : D.dartCircle (Function.update s a true) (a, i) =
      D.dartCircle (Function.update s a true) (a, j)) : i = j := by
  rcases left_eq_or hsa hi hj with rfl | rfl
  · rfl
  · exact absurd e (dartCircle_ne_opp (split_fst h hsa hZ) i)

include h hab hsa hsb hZ hne in
/-- The two arcs of the left pair lie on different circles after the surgery at the second
crossing. -/
theorem left_inj_snd {i j : ZMod 4} (hi : D.smooth s (a, i) = (a, i - 1))
    (hj : D.smooth s (a, j) = (a, j - 1))
    (e : D.dartCircle (Function.update s b true) (a, i) =
      D.dartCircle (Function.update s b true) (a, j)) : i = j := by
  rcases left_eq_or hsa hi hj with rfl | rfl
  · rfl
  · exact absurd e (dartCircle_ne_opp (ne_swap h hab hsa hsb hZ hne) i)

include hsa in
/-- After the surgery at the first crossing every circle through that crossing contains an arc
of the left pair. -/
theorem exists_left_fst (i : ZMod 4) : ∃ j : ZMod 4, D.smooth s (a, j) = (a, j - 1) ∧
    D.dartCircle (Function.update s a true) (a, i) =
      D.dartCircle (Function.update s a true) (a, j) := by
  obtain ⟨r, hr, e⟩ := exists_right_fst hsa i
  have hj := smooth_add_one (smooth_add_two hr)
  have key : ∀ k : ZMod 4, k + 2 + 1 + 1 = k := by decide
  refine ⟨r + 2 + 1, hj, ?_⟩
  rw [dartCircle_update_self_of_pred hsa hj, key]
  exact e

include h hab hsa hsb hZ hne in
/-- After the surgery at the second crossing every circle through that crossing contains an arc
of the left pair. -/
theorem exists_left_snd (j : ZMod 4) : ∃ r : ZMod 4, D.smooth s (a, r) = (a, r - 1) ∧
    D.dartCircle (Function.update s b true) (b, j) =
      D.dartCircle (Function.update s b true) (a, r) := by
  obtain ⟨r, hr, e⟩ := exists_right_snd h hab hsa hsb hZ hne j
  have hl := smooth_add_one hr
  refine ⟨r + 1, hl, ?_⟩
  rw [dartCircle_update_of_ne_of_pred hab hl, add_sub_cancel_right]
  exact e

include h hab hsa hsb hZ hne in
/-- **The two pairs give the two bijections.**  In a ladybug configuration of a planar code, the
circles matched by the left pair are the circles through the first crossing after the surgery
there and through the second crossing after the surgery there that the right pair does not
match. -/
theorem left_iff_not_right (Z₁ : D.Circle (Function.update s a true))
    (Z₂ : D.Circle (Function.update s b true)) :
    (∃ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ∧
        Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
        Z₂ = D.dartCircle (Function.update s b true) (a, i)) ↔
      (∃ i : ZMod 4, Z₁ = D.dartCircle (Function.update s a true) (a, i)) ∧
        (∃ j : ZMod 4, Z₂ = D.dartCircle (Function.update s b true) (b, j)) ∧
        ¬ ∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
          Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
          Z₂ = D.dartCircle (Function.update s b true) (a, i) := by
  constructor
  · intro hl
    refine ⟨?_, ?_, fun hr => not_right_and_left h hab hsa hsb hZ hne hr hl⟩
    · obtain ⟨i, -, e, -⟩ := hl
      exact ⟨i, e⟩
    · obtain ⟨i, -, -, e⟩ := hl
      obtain ⟨j, hj⟩ := through_snd h hab hsa hsb hZ hne i
      exact ⟨j, e.trans hj⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hn⟩
    exact (right_or_left h hab hsa hsb hZ hne i j).resolve_left hn

include h hab hsa hsb hZ hne in
/-- **The matching of the left pair does not depend on the crossing from which the pair is
located.**  For a ladybug configuration of the crossings `a` and `b` of a planar code, two
circles are matched by the left pair located from `a` exactly when they are matched by the left
pair located from `b`. -/
theorem left_symm (Z₁ : D.Circle (Function.update s a true))
    (Z₂ : D.Circle (Function.update s b true)) :
    (∃ i : ZMod 4, D.smooth s (a, i) = (a, i - 1) ∧
        Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
        Z₂ = D.dartCircle (Function.update s b true) (a, i)) ↔
      ∃ i : ZMod 4, D.smooth s (b, i) = (b, i - 1) ∧
        Z₂ = D.dartCircle (Function.update s b true) (b, i) ∧
        Z₁ = D.dartCircle (Function.update s a true) (b, i) := by
  have hne' := ne_swap h hab hsa hsb hZ hne
  have hZ' : ∀ i j : ZMod 4, D.dartCircle s (b, i) = D.dartCircle s (a, j) :=
    fun i j => (hZ j i).symm
  rw [left_iff_not_right h hab hsa hsb hZ hne, left_iff_not_right h hab.symm hsb hsa hZ' hne',
    matched_symm h hab hsa hsb hZ hne Z₁ Z₂]
  exact and_left_comm

include h hab hsa hsb hZ hne in
/-- **The left pair, on the darts of the two crossings.**  In a ladybug configuration of a planar
code, an over dart of `a` and an over dart of `b` lie on one circle after the surgery at `a`
exactly when they do after the surgery at `b`. -/
theorem dartCircle_over_iff {i j : ZMod 4} (hi : D.isOver (a, i) = true)
    (hj : D.isOver (b, j) = true) :
    D.dartCircle (Function.update s a true) (a, i) =
        D.dartCircle (Function.update s a true) (b, j) ↔
      D.dartCircle (Function.update s b true) (a, i) =
        D.dartCircle (Function.update s b true) (b, j) := by
  have hi' : D.smooth s (a, i) = (a, i - 1) := by
    rw [smooth_eq_pred_iff, hi, hsa]
    exact Bool.noConfusion
  have hj' : D.smooth s (b, j) = (b, j - 1) := by
    rw [smooth_eq_pred_iff, hj, hsb]
    exact Bool.noConfusion
  have hZ' : ∀ i j : ZMod 4, D.dartCircle s (b, i) = D.dartCircle s (a, j) :=
    fun i j => (hZ j i).symm
  have key := (left_symm h hab hsa hsb hZ hne
    (D.dartCircle (Function.update s a true) (a, i))
    (D.dartCircle (Function.update s b true) (a, i))).1 ⟨i, hi', rfl, rfl⟩
  obtain ⟨r, hr, e2, e1⟩ := key
  rcases left_eq_or hsb hj' hr with rfl | rfl
  · exact ⟨fun _ => e2, fun _ => e1⟩
  · have n1 : D.dartCircle (Function.update s a true) (b, j) ≠
        D.dartCircle (Function.update s a true) (b, j + 2) := dartCircle_ne_opp hne j
    have n2 : D.dartCircle (Function.update s b true) (b, j) ≠
        D.dartCircle (Function.update s b true) (b, j + 2) :=
      dartCircle_ne_opp (split_fst h hsb hZ') j
    exact ⟨fun e => absurd (e.symm.trans e1) n1, fun e => absurd (e.symm.trans e2) n2⟩

end Face

end LadybugFace

variable {D : Diagram.PD}

/-- The dart `0` or `1` of a crossing that lies on its overcrossing strand. -/
theorem isOver_over (D : Diagram.PD) (c : D.Crossing) :
    D.isOver (c, if D.isOver (c, 0) then (0 : ZMod 4) else 1) = true := by
  cases h0 : D.isOver (c, 0)
  · have h := D.isOver_rot c 0
    rw [h0] at h
    simpa using h
  · simpa using h0

/-- **The left pair, on the faces of the cube.**  On a ladybug face of the cube of a planar code,
spanned by the crossings `a` and `b`, the arcs at over darts of `a` and of `b` lie on one circle
after the surgery at `a` exactly when they do after the surgery at `b`. -/
theorem circleOf_over_iff_of_ladybug (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false) {i j : ZMod 4}
    (hi : D.isOver (a, i) = true) (hj : D.isOver (b, j) = true)
    (hl : CubeChains.Ladybug (D.circleOf s) (D.circleOf (Function.update s b true))
      (D.edgeOf (a, i)) (D.edgeOf (a, i + 2))) :
    D.circleOf (Function.update s a true) (D.edgeOf (a, i)) =
        D.circleOf (Function.update s a true) (D.edgeOf (b, j)) ↔
      D.circleOf (Function.update s b true) (D.edgeOf (a, i)) =
        D.circleOf (Function.update s b true) (D.edgeOf (b, j)) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := (ladybug_circleOf_iff h hab hsa hsb i).1 hl
  have key := LadybugFace.dartCircle_over_iff h k1 k2 k3 k4 k5 hj hi
  exact ⟨fun e => (key.2 e.symm).symm, fun e => (key.1 e.symm).symm⟩

/-- **The cube of resolutions of a planar code, marked at the over darts.**  Mark the two strands
at every crossing by the arcs ending at its two over darts.  Then the cube of resolutions of a
planar code satisfies the hypotheses `CubeChains.IsLadybugCube` of the quiver of labellings, as
it does when the crossings are marked at their under darts. -/
theorem isLadybugCube_over (h : D.IsPlanar) :
    CubeChains.IsLadybugCube D.circleOf
      (fun c => D.edgeOf (c, if D.isOver (c, 0) then (0 : ZMod 4) else 1))
      (fun c => D.edgeOf (c, (if D.isOver (c, 0) then (0 : ZMod 4) else 1) + 2)) := by
  refine CubeChains.isLadybugCube_of D.circleOf_surjective
    (fun s c hc => h.mergeOrSplit_dart s c hc _)
    (fun s a b hab hsa hsb hl =>
      circleOf_over_iff_of_ladybug h hab hsa hsb (isOver_over D a) (isOver_over D b) hl) ?_
  obtain ⟨W, hW⟩ := exists_sides_of_ladybug h
  exact ⟨W, fun s a b hab hsa hsb hl => hW s a b _ hab hsa hsb hl⟩

end KhovanovB
