import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Intersection

/-!
# A third Reidemeister move has one triangle

A third Reidemeister move slides a strand across the crossing of two others.  It takes place at a
triangular face of the diagram: every crossing is kept, and at the corners the sides of the
triangle change places with the ends outside it.  The two planar diagrams and the way in which the
darts of the first become darts of the second determine the triangle.

The proof compares the checkerboard colourings of the two diagrams.  At each dart they agree or
disagree, and along an edge this changes exactly when one end is at a corner of the triangle and
the other is not.  So a second triangle has all corners of the first one or none of them.  With
none, the sides of the first triangle would close up to three circles that cross in pairs, at its
corners only, which the plane does not allow.  With all, the second triangle lies across from the
first one at every corner, as three corners cannot alternate; then the sides close up as before,
or the move would make curls.

## Main definitions

* `KhovanovRozansky.TriangleSlide.IsTriangle`: three darts run around a triangular face.
* `KhovanovRozansky.TriangleSlide.IsSlide`: two codes are related by a third move at a triangle.

## Main results

* `KhovanovRozansky.TriangleSlide.IsSlide.exists_eq_add`: the triangle is unique.
-/

namespace KhovanovRozansky.TriangleSlide

open Diagram LinkPoly.Mutation

/-- A function on the integers modulo `3` with no change from one to the next is constant. -/
theorem eq_of_add_one_eq {A : Type*} {f : ZMod 3 → A} (h : ∀ i, f (i + 1) = f i) (i j : ZMod 3) :
    f i = f j := by
  rcases (by decide : ∀ i j : ZMod 3, i = j ∨ i = j + 1 ∨ i = j + 1 + 1) i j with rfl | rfl | rfl
  · rfl
  · exact h j
  · exact (h _).trans (h j)

/-- The darts `a 0, a 1, a 2` run around a triangular face of the code. -/
structure IsTriangle (X : PD) (a : ZMod 3 → X.Dart) : Prop where
  rot_edge : ∀ i, X.rot (X.edge (a i)) = a (i + 1)
  injective : Function.Injective fun i => (a i).1

/-- The flow around a circle with the crossings of the darts `d` and `e`. -/
def circleFlow {X : PD} (d e x : X.Dart) : ℤ :=
  ((if x = d then 1 else 0) - if x = e then 1 else 0) +
    ((if x = X.opp e then 1 else 0) - if x = X.opp d then 1 else 0)

/-- Along an edge of a closed curve the flow is reversed. -/
theorem circleFlow_edge {X : PD} {d e : X.Dart} (h : X.edge d = e)
    (h' : X.edge (X.opp d) = X.opp e) (x : X.Dart) :
    circleFlow d e (X.edge x) = -circleFlow d e x := by
  have key : ∀ {u v : X.Dart}, X.edge u = v → (X.edge x = u ↔ x = v) := fun {u v} huv =>
    ⟨fun hx => by rw [← huv, ← hx, X.edge_edge], fun hx => by rw [hx, ← huv, X.edge_edge]⟩
  have inv : ∀ {u v : X.Dart}, X.edge u = v → X.edge v = u := fun {u v} huv => by
    rw [← huv, X.edge_edge]
  simp only [circleFlow, key h, key (inv h), key h', key (inv h')]
  ring

/-- What flows into a crossing flows out of it. -/
theorem sum_circleFlow {X : PD} (d e : X.Dart) (c : X.Crossing) :
    ∑ i : ZMod 4, circleFlow d e (c, i) = 0 := by
  have key : ∀ u : X.Dart, (∑ i : ZMod 4, if (c, i) = u then (1 : ℤ) else 0) =
      if c = u.1 then 1 else 0 := by
    rintro ⟨k, j⟩
    by_cases hc : c = k
    · subst hc
      simp [Prod.ext_iff]
    · simp [Prod.ext_iff, hc]
  simp only [circleFlow, Finset.sum_add_distrib, Finset.sum_sub_distrib, key]
  exact (sub_add_sub_cancel _ _ _).trans (sub_self _)

/-- There is no flow at the other crossings. -/
theorem circleFlow_eq_zero {X : PD} {d e : X.Dart} {c : X.Crossing} (hd : c ≠ d.1) (he : c ≠ e.1)
    (i : ZMod 4) : circleFlow d e (c, i) = 0 := by
  have key : ∀ {u : X.Dart}, c ≠ u.1 → (c, i) ≠ u := fun hu h => hu (congrArg Prod.fst h)
  simp [circleFlow, key hd, key he, key (u := X.opp d) hd, key (u := X.opp e) he]

namespace IsTriangle

variable {X : PD} {a a' : ZMod 3 → X.Dart}

/-- A side of a triangle ends at the next corner. -/
theorem edge_fst (h : IsTriangle X a) (i : ZMod 3) : (X.edge (a i)).1 = (a (i + 1)).1 :=
  (congrArg Prod.fst (h.rot_edge i) :)

/-- The sides of a triangle do not close up to three circles that cross in pairs. -/
theorem exists_edge_opp_ne (h : IsTriangle X a) :
    ∃ i, X.edge (X.opp (a i)) ≠ X.opp (X.edge (a i)) := by
  by_contra! h'
  have key := sum_crossPairing_eq_zero X X.planar.out (circleFlow (a 0) (X.edge (a 0)))
    (circleFlow (a 1) (X.edge (a 1))) (circleFlow_edge rfl (h' 0)) (circleFlow_edge rfl (h' 1))
    (sum_circleFlow _ _) (sum_circleFlow _ _)
  have h01 : (a 0).1 ≠ (a 1).1 := h.injective.ne (by decide)
  have h02 : (a 0).1 ≠ (a 2).1 := h.injective.ne (by decide)
  have h12 : (a 1).1 ≠ (a 2).1 := h.injective.ne (by decide)
  have e0 : (X.edge (a 0)).1 = (a 1).1 := h.edge_fst 0
  have e1 : (X.edge (a 1)).1 = (a 2).1 := h.edge_fst 1
  rw [Finset.sum_eq_single (a 1).1] at key
  · obtain ⟨⟨c, k⟩, hk⟩ : ∃ d, a 1 = d := ⟨_, rfl⟩
    rw [hk] at key h01 h12 e0 e1
    have hE : X.edge (a 0) = (c, k - 1) := by
      have h1 := h.rot_edge 0
      rw [zero_add, hk] at h1
      exact Prod.ext e0 (eq_sub_of_add_eq (congrArg Prod.snd h1 :))
    have hx : ∀ i, circleFlow (a 0) (X.edge (a 0)) (c, i) =
        (if i = k + 1 then 1 else 0) - if i = k - 1 then 1 else 0 := fun i => by
      simp only [circleFlow, hE, PD.opp, Prod.ext_iff, eq_false h01.symm, true_and, false_and,
        if_false, show k - 1 + 2 = k + 1 by ring]
      ring
    have hy : ∀ i, circleFlow (c, k) (X.edge (c, k)) (c, i) =
        (if i = k then 1 else 0) - if i = k + 2 then 1 else 0 := fun i => by
      simp only [circleFlow, e1, PD.opp, Prod.ext_iff, eq_false h12, true_and, false_and,
        if_false]
      ring
    simp only [hx, hy] at key
    exact (by decide : ∀ k : ZMod 4, crossPairing (fun i => (if i = k + 1 then 1 else 0) -
      if i = k - 1 then 1 else 0) (fun i => (if i = k then 1 else 0) -
        if i = k + 2 then 1 else 0) ≠ 0) k key
  · intro c _ hc
    by_cases h0 : c = (a 0).1
    · have hz := circleFlow_eq_zero (d := a 1) (e := X.edge (a 1)) (c := c) hc
        (by rw [e1, h0]; exact h02)
      simp [crossPairing, hz]
    · have hz := circleFlow_eq_zero (d := a 0) (e := X.edge (a 0)) (c := c) h0
        (by rw [e0]; exact hc)
      simp [crossPairing, hz]
  · exact fun hc => absurd (Finset.mem_univ _) hc

/-- The darts at a corner of a triangle are the two sides there and the darts across from them. -/
theorem eq_of_fst_eq (h : IsTriangle X a) {i : ZMod 3} {d : X.Dart} (hd : (a (i + 1)).1 = d.1) :
    d = a (i + 1) ∨ d = X.edge (a i) ∨ d = X.opp (a (i + 1)) ∨ d = X.opp (X.edge (a i)) := by
  obtain ⟨c, k⟩ := d
  obtain ⟨⟨c', l⟩, hl⟩ : ∃ d, a (i + 1) = d := ⟨_, rfl⟩
  rw [hl] at hd ⊢
  obtain rfl : c' = c := hd
  have hE : X.edge (a i) = (c', l - 1) := by
    have h1 := h.rot_edge i
    rw [hl] at h1
    exact Prod.ext (congrArg Prod.fst h1 :) (eq_sub_of_add_eq (congrArg Prod.snd h1 :))
  rw [hE]
  simp only [PD.opp, Prod.mk.injEq, true_and]
  exact (by decide : ∀ k l : ZMod 4, k = l ∨ k = l - 1 ∨ k = l + 2 ∨ k = l - 1 + 2) k l

/-- The darts across from the sides of a triangle are not on its sides. -/
theorem opp_ne (h : IsTriangle X a) (i j : ZMod 3) :
    X.opp (a i) ≠ a j ∧ X.opp (a i) ≠ X.edge (a j) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h0 := congrArg Prod.fst e
    obtain rfl : i = j := h.injective h0
    exact X.opp_ne _ e
  · have h0 := (congrArg Prod.fst e).trans (h.edge_fst j)
    obtain rfl : i = j + 1 := h.injective h0
    have h1 := h.rot_edge j
    rw [← e, ← X.rot_rot] at h1
    exact X.rot_rot_rot_ne _ h1

/-- Nor are those across from their ends. -/
theorem opp_edge_ne (h : IsTriangle X a) (i j : ZMod 3) :
    X.opp (X.edge (a i)) ≠ a j ∧ X.opp (X.edge (a i)) ≠ X.edge (a j) := by
  refine ⟨fun e => (h.opp_ne j i).2 (by rw [← e, X.opp_opp]), fun e => ?_⟩
  have h0 := (h.edge_fst i).symm.trans ((congrArg Prod.fst e).trans (h.edge_fst j))
  obtain rfl : i = j := add_right_cancel (h.injective h0)
  exact X.opp_ne _ e

/-- Triangles with a common side are one. -/
theorem eq_add_of_eq (h : IsTriangle X a) (h' : IsTriangle X a') {i j : ZMod 3} (he : a' j = a i)
    (l : ZMod 3) : a' l = a (l + (i - j)) := by
  have h1 : a' (j + 1) = a (i + 1) := by rw [← h'.rot_edge, ← h.rot_edge, he]
  have h2 : a' (j + 1 + 1) = a (i + 1 + 1) := by rw [← h'.rot_edge, ← h.rot_edge, h1]
  rcases (by decide : ∀ j l : ZMod 3, l = j ∨ l = j + 1 ∨ l = j + 1 + 1) j l with rfl | rfl | rfl
  · rw [he, add_sub_cancel]
  · rw [h1]
    congr 1
    ring
  · rw [h2]
    congr 1
    ring

/-- A colouring of the faces is constant on a triangle. -/
theorem colour_eq (h : IsTriangle X a) {A : Type*} {χ : X.Dart → A}
    (h₁ : ∀ d, χ (X.rot (X.edge d)) = χ d) (i j : ZMod 3) : χ (a i) = χ (a j) :=
  eq_of_add_one_eq (f := fun i => χ (a i)) (fun i => by rw [← h.rot_edge, h₁]) i j

end IsTriangle

/-! ### The slide of a strand across a crossing -/

variable {X Y : PD}

open Classical in
/-- The dart of `Y` at which an end outside a triangle of `X` is after a third move: at a corner
it is at the other crossing of its strand. -/
noncomputable def farDart (σ : X.Dart → Y.Dart) (a : ZMod 3 → X.Dart) (d : X.Dart) : Y.Dart :=
  if ∃ i, (a i).1 = d.1 then σ (X.edge (X.opp d)) else σ d

theorem farDart_of_corner {σ : X.Dart → Y.Dart} {a : ZMod 3 → X.Dart} {d : X.Dart}
    (h : ∃ i, (a i).1 = d.1) : farDart σ a d = σ (X.edge (X.opp d)) := if_pos h

theorem farDart_of_not_corner {σ : X.Dart → Y.Dart} {a : ZMod 3 → X.Dart} {d : X.Dart}
    (h : ¬ ∃ i, (a i).1 = d.1) : farDart σ a d = σ d := if_neg h

/-- The code `Y` arises from `X` by a third move at the triangle `a`, the darts going along `σ`. -/
structure IsSlide (σ : X.Dart → Y.Dart) (a : ZMod 3 → X.Dart) : Prop extends IsTriangle X a where
  exists_triangle : ∃ y, IsTriangle Y y ∧ ∀ i, ∃ j, σ (X.opp (a i)) = y j
  edge_farDart : ∀ d, (∀ i, d ≠ a i ∧ d ≠ X.edge (a i)) →
    Y.edge (farDart σ a d) = farDart σ a (X.edge d)

namespace IsSlide

variable {σ : X.Dart → Y.Dart} {a a' : ZMod 3 → X.Dart}

/-- The colour of a dart in `Y`, compared with that in `X`, changes exactly at the corners. -/
theorem colour_edge (hσ : ∀ d, σ (X.rot d) = Y.rot (σ d)) (h : IsSlide σ a) {χ : X.Dart → Bool}
    (h₂ : ∀ d, χ (X.edge d) = !χ d) (hr : ∀ d, χ (X.rot d) = !χ d) {χ' : Y.Dart → Bool}
    (h₁' : ∀ d, χ' (Y.rot (Y.edge d)) = χ' d) (h₂' : ∀ d, χ' (Y.edge d) = !χ' d)
    (hr' : ∀ d, χ' (Y.rot d) = !χ' d) (d : X.Dart) :
    ((χ' (σ (X.edge d)) ^^ χ (X.edge d)) ^^ decide (∃ i, (a i).1 = (X.edge d).1)) =
      ((χ' (σ d) ^^ χ d) ^^ decide (∃ i, (a i).1 = d.1)) := by
  have ho : ∀ d, χ (X.opp d) = χ d := fun d => by rw [← X.rot_rot, hr, hr, Bool.not_not]
  have hso : ∀ d, χ' (σ (X.opp d)) = χ' (σ d) := fun d => by
    rw [← X.rot_rot, hσ, hσ, hr', hr', Bool.not_not]
  obtain ⟨y, hy, hay⟩ := h.exists_triangle
  have hface : ∀ i j, χ' (σ (a i)) = χ' (σ (a j)) := fun i j => by
    obtain ⟨k, hk⟩ := hay i
    obtain ⟨l, hl⟩ := hay j
    rw [← hso, ← hso (a j), hk, hl, hy.colour_eq h₁']
  have hin : ∀ i, χ' (σ (X.edge (a i))) = !χ' (σ (a i)) := fun i => by
    rw [hface i (i + 1), ← h.rot_edge, hσ, hr', Bool.not_not]
  have hcorner : ∀ i, (∃ j, (a j).1 = (a i).1) ∧ ∃ j, (a j).1 = (X.edge (a i)).1 := fun i =>
    ⟨⟨i, rfl⟩, i + 1, (h.edge_fst i).symm⟩
  by_cases hd : ∃ i, d = a i ∨ d = X.edge (a i)
  · obtain ⟨i, rfl | rfl⟩ := hd
    · simp only [hcorner, hin, h₂, decide_true]
      cases χ' (σ (a i)) <;> cases χ (a i) <;> rfl
    · simp only [X.edge_edge, hcorner, hin, h₂, decide_true]
      cases χ' (σ (a i)) <;> cases χ (a i) <;> rfl
  push Not at hd
  have hfar : ∀ e, (∀ i, e ≠ a i ∧ e ≠ X.edge (a i)) →
      ((χ' (σ e) ^^ χ e) ^^ decide (∃ i, (a i).1 = e.1)) = (χ' (farDart σ a e) ^^ χ e) := by
    intro e he
    by_cases hc : ∃ i, (a i).1 = e.1
    · rw [farDart, if_pos hc, decide_eq_true hc]
      obtain ⟨i, hi⟩ := hc
      rw [← sub_add_cancel i 1] at hi
      rcases h.eq_of_fst_eq hi with rfl | rfl | rfl | rfl
      · exact absurd rfl (he _).1
      · exact absurd rfl (he _).2
      · rw [X.opp_opp, hin, hso]
        cases χ' (σ (a (i - 1 + 1))) <;> cases χ (X.opp (a (i - 1 + 1))) <;> rfl
      · rw [X.opp_opp, X.edge_edge, hso, hin]
        cases χ' (σ (a (i - 1))) <;> cases χ (X.opp (X.edge (a (i - 1)))) <;> rfl
    · rw [farDart, if_neg hc, decide_eq_false hc, Bool.xor_false]
  have hd' : ∀ i, X.edge d ≠ a i ∧ X.edge d ≠ X.edge (a i) := fun i =>
    ⟨fun e => (hd i).2 (by rw [← e, X.edge_edge]), fun e => (hd i).1 (by
      rw [← X.edge_edge d, e, X.edge_edge])⟩
  rw [hfar _ hd', hfar _ hd, ← h.edge_farDart d hd, h₂, h₂']
  cases χ' (farDart σ a d) <;> cases χ d <;> rfl

/-- If the ends outside the triangle bound a second one, a third move leaves a curl at every
crossing. -/
theorem edge_of_opp (h : IsSlide σ a)
    (hop : ∀ i, X.rot (X.edge (X.opp (a i))) = X.opp (a (i - 1))) (i : ZMod 3) :
    Y.edge (σ (X.edge (a i))) = σ (a (i + 1)) := by
  have key := h.edge_farDart (X.opp (a i)) fun j => h.opp_ne i j
  have he : X.edge (X.opp (a i)) = X.opp (X.edge (a (i + 1))) := by
    apply X.rotPerm.injective
    change X.rot _ = X.rot _
    rw [hop, ← X.rot_rot, ← X.rot_rot, h.rot_edge,
      (by decide : ∀ i : ZMod 3, i - 1 = i + 1 + 1) i]
  rw [farDart_of_corner (d := X.opp (a i)) ⟨i, rfl⟩, he,
    farDart_of_corner (d := X.opp (X.edge (a (i + 1)))) ⟨i + 1 + 1, (h.edge_fst _).symm⟩,
    X.opp_opp, X.opp_opp, X.edge_edge] at key
  exact key

/-- **A third move has one triangle.**  Two triangles of a planar code at which a third move gives
the same planar code, with the same darts, are one. -/
theorem exists_eq_add (hσ : ∀ d, σ (X.rot d) = Y.rot (σ d)) (hinj : Function.Injective σ)
    (h : IsSlide σ a) (h' : IsSlide σ a') : ∃ k, ∀ i, a' i = a (i + k) := by
  obtain ⟨χ, h₁, h₂⟩ := X.isPlanar.exists_checkerboard
  obtain ⟨χ', h₁', h₂'⟩ := Y.isPlanar.exists_checkerboard
  have hr := X.checkerboard_rot h₁ h₂
  have hr' := Y.checkerboard_rot h₁' h₂'
  by_cases heq : ∃ i j, a' j = a i
  · obtain ⟨i, j, e⟩ := heq
    exact ⟨_, h.toIsTriangle.eq_add_of_eq h'.toIsTriangle e⟩
  push Not at heq
  exfalso
  -- the second triangle has all corners of the first one or none
  have hstep : ∀ i, decide (∃ j, (a' j).1 = (a (i + 1)).1) = decide (∃ j, (a' j).1 = (a i).1) := by
    intro i
    have e := h.colour_edge hσ h₂ hr h₁' h₂' hr' (a i)
    have e' := h'.colour_edge hσ h₂ hr h₁' h₂' hr' (a i)
    rw [decide_eq_true (⟨i, rfl⟩ : ∃ j, (a j).1 = (a i).1),
      decide_eq_true (⟨i + 1, (h.edge_fst i).symm⟩ : ∃ j, (a j).1 = (X.edge (a i)).1)] at e
    rw [Bool.xor_left_inj] at e
    rw [e, Bool.xor_right_inj] at e'
    rw [← h.edge_fst, e']
  have hall : ∀ i, (∃ j, (a' j).1 = (a i).1) ↔ ∃ j, (a' j).1 = (a 0).1 := fun i =>
    decide_eq_decide.1
      (eq_of_add_one_eq (f := fun i => decide (∃ j, (a' j).1 = (a i).1)) hstep i 0)
  by_cases hc : ∃ j, (a' j).1 = (a 0).1
  · have hpair : ∀ i, ∃ j, a' j = X.rot (a i) ∨ a' j = X.opp (a i) ∨ X.rot (a' j) = a i := by
      intro i
      obtain ⟨j, hj⟩ := (hall i).2 hc
      refine ⟨j, ?_⟩
      have hne := heq i j
      obtain ⟨⟨c, k⟩, hk⟩ : ∃ d, a i = d := ⟨_, rfl⟩
      obtain ⟨⟨c', l⟩, hl⟩ : ∃ d, a' j = d := ⟨_, rfl⟩
      rw [hk, hl] at hj hne ⊢
      obtain rfl : c' = c := hj
      have hne' : l ≠ k := fun e => hne (congrArg _ e)
      simp only [PD.rot, PD.opp, Prod.mk.injEq, true_and]
      exact (by decide : ∀ k l : ZMod 4, l ≠ k → l = k + 1 ∨ l = k + 2 ∨ l + 1 = k) k l hne'
    have ho : ∀ d, χ (X.opp d) = χ d := fun d => by rw [← X.rot_rot, hr, hr, Bool.not_not]
    have hcol := h.colour_eq h₁
    have hcol' := h'.colour_eq h₁
    by_cases ht : χ (a' 0) = χ (a 0)
    · -- the second triangle lies across all corners of the first one
      have hopp : ∀ i, ∃ j, a' j = X.opp (a i) := fun i => by
        obtain ⟨j, hj | hj | hj⟩ := hpair i
        · have := congrArg χ hj
          rw [hr, hcol' j 0, hcol i 0, ht] at this
          simp at this
        · exact ⟨j, hj⟩
        · have := congrArg χ hj
          rw [hr, hcol' j 0, hcol i 0, ht] at this
          simp at this
      choose f hf using hopp
      have hfi : Function.Injective f := fun i i' e => h.injective (congrArg Prod.fst
        (X.oppPerm.injective ((hf i).symm.trans ((congrArg a' e).trans (hf i')))))
      rcases (by decide : ∀ f : ZMod 3 → ZMod 3, Function.Injective f →
        (∀ i, f (i + 1) = f i + 1) ∨ ∀ i, f i = f (i + 1) + 1) f hfi with hf' | hf'
      · obtain ⟨i, hi⟩ := h.exists_edge_opp_ne
        refine hi (X.rotPerm.injective ?_)
        change X.rot _ = X.rot _
        rw [← hf, h'.rot_edge, ← hf', hf, ← h.rot_edge]
        exact Prod.ext rfl (add_right_comm _ _ _)
      · have hop : ∀ i, X.rot (X.edge (X.opp (a i))) = X.opp (a (i - 1)) := fun i => by
          rw [← hf, h'.rot_edge, ← hf, hf' (i - 1), sub_add_cancel]
        have hop' : ∀ m, X.rot (X.edge (X.opp (a' m))) = X.opp (a' (m - 1)) := fun m => by
          obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hfi) m
          rw [hf, X.opp_opp, h.rot_edge, hf' i, add_sub_cancel_right, hf, X.opp_opp]
        obtain ⟨y, hy, hay⟩ := h.exists_triangle
        obtain ⟨k, hk⟩ := hay 0
        have key := h'.edge_of_opp hop' (f 0 - 1)
        have hs : (σ (X.edge (a' (f 0 - 1)))).1 = (σ (a' (f 0 - 1 + 1))).1 := by
          rw [← h'.rot_edge, hσ]
          rfl
        rw [sub_add_cancel, hf, hk] at key hs
        have h3 := hy.edge_fst k
        rw [← key, Y.edge_edge, hs] at h3
        exact (by decide : ∀ k : ZMod 3, k ≠ k + 1) k (hy.injective h3)
    · -- the corners would alternate
      have hA : ∀ i, (∃ j, a' j = X.rot (a i)) → ∃ j, X.rot (a' j) = a (i + 1) := by
        rintro i ⟨j, hj⟩
        refine ⟨j - 1, ?_⟩
        have e := h'.rot_edge (j - 1)
        rw [sub_add_cancel, hj] at e
        rw [← h.rot_edge, ← X.rotPerm.injective e, X.edge_edge]
      have hB : ∀ i, (∃ j, X.rot (a' j) = a (i + 1)) → ∃ j, a' j = X.rot (a i) := by
        rintro i ⟨j, hj⟩
        refine ⟨j + 1, ?_⟩
        rw [← h.rot_edge] at hj
        rw [← h'.rot_edge, X.rotPerm.injective hj, X.edge_edge]
      have hAB : ∀ i, (∃ j, a' j = X.rot (a i)) ∨ ∃ j, X.rot (a' j) = a i := fun i => by
        obtain ⟨j, hj | hj | hj⟩ := hpair i
        · exact .inl ⟨j, hj⟩
        · refine absurd ?_ ht
          rw [hcol' 0 j, hj, ho, hcol i 0]
        · exact .inr ⟨j, hj⟩
      have hno : ∀ i, (∃ j, a' j = X.rot (a i)) → ¬ ∃ j, X.rot (a' j) = a i := by
        rintro i ⟨j, hj⟩ ⟨j', hj'⟩
        have h0 : (a' j).1 = (a' j').1 := by
          rw [hj]
          exact (congrArg Prod.fst hj' :).symm
        obtain rfl : j = j' := h'.injective h0
        rw [hj] at hj'
        exact X.rot_rot_ne _ hj'
      have hiff : ∀ i, (∃ j, a' j = X.rot (a i)) ↔ ¬ ∃ j, a' j = X.rot (a (i + 1)) := fun i =>
        ⟨fun e e' => hno _ e' (hA i e), fun e => hB i ((hAB (i + 1)).resolve_left e)⟩
      have e0 := hiff 0
      have e1 := hiff 1
      have e2 := hiff 2
      rw [zero_add] at e0
      rw [show (1 : ZMod 3) + 1 = 2 from rfl] at e1
      rw [show (2 : ZMod 3) + 1 = 0 from rfl] at e2
      have h0 := fun h => e2.1 (not_not.1 (mt e1.2 (e0.1 h))) h
      exact h0 (not_not.1 (mt e2.2 (e1.1 (not_not.1 (mt e0.2 h0)))))
  · -- apart from each other, the sides of the first triangle close up to circles
    obtain ⟨i, hi⟩ := h.exists_edge_opp_ne
    have hn : ∀ i, ¬ ∃ j, (a' j).1 = (a i).1 := fun i => mt (hall i).1 hc
    have hout : ∀ j, a i ≠ a' j ∧ a i ≠ X.edge (a' j) := fun j =>
      ⟨fun e => hn i ⟨j, congrArg Prod.fst e.symm⟩, fun e =>
        hn i ⟨j + 1, (h'.edge_fst j).symm.trans (congrArg Prod.fst e.symm)⟩⟩
    have key' := h'.edge_farDart (a i) hout
    rw [farDart_of_not_corner (hn i), farDart_of_not_corner (by
      rw [h.edge_fst]; exact hn (i + 1))] at key'
    have key := h.edge_farDart (X.opp (X.edge (a i))) fun j => h.opp_edge_ne i j
    rw [farDart_of_corner (d := X.opp (X.edge (a i))) ⟨i + 1, (h.edge_fst i).symm⟩, X.opp_opp,
      X.edge_edge, key'] at key
    by_cases hcor : ∃ j, (a j).1 = (X.edge (X.opp (X.edge (a i)))).1
    · rw [farDart_of_corner hcor] at key
      have e := congrArg (fun d => X.opp (X.edge d)) (hinj key)
      simp only [X.edge_edge, X.opp_opp] at e
      exact hi (by rw [e, X.edge_edge])
    · rw [farDart_of_not_corner hcor] at key
      exact hcor ⟨i + 1, (h.edge_fst i).symm.trans (congrArg Prod.fst (hinj key))⟩

end IsSlide

end KhovanovRozansky.TriangleSlide
