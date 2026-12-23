import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.Layout.OfSubdivision
import Canon.Lemmas.Diagram.MoveForms

/-!
# Two arcs passing through two new crossings and the second Reidemeister move

One proof of the library compares two planar codes `P` and `Y` by `Diagram.PD.IsSubdivision`: two
different arcs of `P` pass in `Y` through two further crossings, one of them over the other at both,
and nothing else changes.  The second Reidemeister move on codes is `Diagram.PD.IsOmega2`.

The two notions agree as follows.  The arcs between the two new crossings bound a face exactly if
the crossings have opposite signs, and then `Y` is obtained from `P` by a second move.  Conversely a
second move that pushes one arc over a different arc, with the labels and the directions kept, is of
this form.

## Main results

* `Published2.Links.Diagram.exists_face_iff`: the face between the new crossings.
* `Published2.Links.Diagram.isOmega2`: subdivisions with crossings of opposite signs are second
  moves.
* `Published2.Links.Diagram.exists_isSubdivision`: second moves between different arcs are
  subdivisions.
-/

open Diagram Diagram.PD

namespace Published2.Links.Diagram

section Straighten

variable {D : PD} {cs : List D.Crossing} {c : D.Crossing}

/-- A dart at another crossing. -/
private theorem ne_mk {w : D.Dart} (hw : w.1 ≠ c) (i : ZMod 4) : w ≠ (c, i) := fun e =>
  hw (congrArg Prod.fst e)

/-- A dart off the crossing `c` whose arc does not end there keeps its arc when the strands through
`c` are pulled straight. -/
theorem straightened_cons_of_ne {d : D.Dart} (hd : d.1 ≠ c) (h : (D.straightened cs d).1 ≠ c) :
    D.straightened (c :: cs) d = D.straightened cs d := by
  have he : Function.Involutive (D.straightened cs) := D.straightened_straightened cs
  have h1 := detach_of_apply_ne he (ne_mk hd 0) (ne_mk hd 2) (ne_mk h 0) (ne_mk h 2)
  exact (detach_of_apply_ne (detach_involutive he _ _) (ne_mk hd 1) (ne_mk hd 3)
    (by rw [h1]; exact ne_mk h 1) (by rw [h1]; exact ne_mk h 3)).trans h1

/-- The arc of a dart off the crossing `c` that ends there runs on to the end of the arc behind
`c`, if that lies elsewhere. -/
theorem straightened_cons_of_eq {d : D.Dart} (hd : d.1 ≠ c) (h : (D.straightened cs d).1 = c)
    (h' : (D.straightened cs (D.opp (D.straightened cs d))).1 ≠ c) :
    D.straightened (c :: cs) d = D.straightened cs (D.opp (D.straightened cs d)) := by
  have he : Function.Involutive (D.straightened cs) := D.straightened_straightened cs
  have hne := D.straightened_ne cs
  have hS : Function.Involutive D.opp := D.opp_opp
  have nc : ∀ {i j : ZMod 4}, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun h e =>
    h (congrArg Prod.snd e)
  obtain ⟨i, hi⟩ : ∃ i, D.straightened cs d = (c, i) := ⟨_, Prod.ext h rfl⟩
  show detach (detach (D.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3) d = _
  have hi4 : (i = 0 ∨ i = 2) ∨ i = 1 ∨ i = 3 := by clear hi; revert i; decide
  rcases hi4 with hi4 | hi4
  · have h1 : detach (D.straightened cs) (c, 0) (c, 2) d =
        D.straightened cs (D.opp (D.straightened cs d)) :=
      detach_of_apply_eq he hne hS (nc (by decide)) rfl
        (hi4.imp (fun e => by rw [hi, e]) fun e => by rw [hi, e])
    exact (detach_of_apply_ne (detach_involutive he _ _) (ne_mk hd 1) (ne_mk hd 3)
      (by rw [h1]; exact ne_mk h' 1) (by rw [h1]; exact ne_mk h' 3)).trans h1
  · have hi0 : i ≠ 0 ∧ i ≠ 2 ∧ i + 2 ≠ 0 ∧ i + 2 ≠ 2 := by
      rcases hi4 with rfl | rfl <;> decide
    have h1 : detach (D.straightened cs) (c, 0) (c, 2) d = D.straightened cs d :=
      detach_of_apply_ne he (ne_mk hd 0) (ne_mk hd 2) (by rw [hi]; exact nc hi0.1)
        (by rw [hi]; exact nc hi0.2.1)
    have h2 := detach_of_apply_eq (S := D.opp) (a := (c, 1)) (b := (c, 3)) (d := d)
      (detach_involutive he (c, 0) (c, 2)) (fun x => detach_ne hne _ _ x) hS (nc (by decide)) rfl
      (hi4.imp (fun e => by rw [h1, hi, e]) fun e => by rw [h1, hi, e])
    rw [h1] at h2
    refine h2.trans (detach_of_apply_ne he ?_ ?_ (ne_mk h' 0) (ne_mk h' 2))
    · rw [hi]; exact nc hi0.2.2.1
    · rw [hi]; exact nc hi0.2.2.2

/-- A strand that passes through two crossings `A` and `B`, one after the other, joins the darts
before and behind them when both are pulled straight. -/
theorem straightened_pair {A B : D.Crossing} (hAB : A ≠ B) {w p q : D.Dart} (hA : w.1 ≠ A)
    (hB : w.1 ≠ B) (hp : D.edge w = p) (hq : D.edge (D.opp p) = q)
    (hpq : (p.1 = A ∧ q.1 = B) ∨ (p.1 = B ∧ q.1 = A)) (hA' : (D.edge (D.opp q)).1 ≠ A)
    (hB' : (D.edge (D.opp q)).1 ≠ B) :
    D.straightened [A, B] w = D.edge (D.opp q) := by
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : D.straightened [B] w = p :=
      (straightened_cons_of_ne (cs := []) hB (by
        show (D.edge w).1 ≠ _
        rw [hp, h1]
        exact hAB)).trans hp
    have e2 : D.straightened [B] (D.opp p) = D.edge (D.opp q) := by
      refine (straightened_cons_of_eq (cs := []) (d := D.opp p) (fun e => hAB (h1.symm.trans e))
        ((congrArg Prod.fst hq).trans h2) ?_).trans ?_
      · show (D.edge (D.opp (D.edge _))).1 ≠ _
        rw [hq]
        exact hB'
      · show D.edge (D.opp (D.edge _)) = _
        rw [hq]
    rw [straightened_cons_of_eq hA (by rw [e1]; exact h1)] <;> rw [e1, e2]
    exact hA'
  · have e1 : D.straightened [B] w = q := by
      refine (straightened_cons_of_eq (cs := []) hB ((congrArg Prod.fst hp).trans h1) ?_).trans ?_
      · show (D.edge (D.opp (D.edge _))).1 ≠ _
        rw [hp, hq, h2]
        exact hAB
      · show D.edge (D.opp (D.edge _)) = _
        rw [hp, hq]
    have e2 : D.straightened [B] (D.opp q) = D.edge (D.opp q) :=
      straightened_cons_of_ne (cs := []) (d := D.opp q) (fun e => hAB (h2.symm.trans e)) hB'
    rw [straightened_cons_of_eq hA (by rw [e1]; exact h2)] <;> rw [e1, e2]
    exact hA'

/-- If no arc joins two darts of the crossing `c`, no strand closes up there. -/
theorem closedStrands_cons (h : ∀ i, (D.straightened cs (c, i)).1 ≠ c) :
    D.closedStrands (c :: cs) = D.closedStrands cs := by
  have he : Function.Involutive (D.straightened cs) := D.straightened_straightened cs
  have nc : ∀ {i j : ZMod 4}, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun h e =>
    h (congrArg Prod.snd e)
  have h1 : detach (D.straightened cs) (c, 0) (c, 2) (c, 1) = D.straightened cs (c, 1) :=
    detach_of_apply_ne he (nc (by decide)) (nc (by decide)) (ne_mk (h 1) 0) (ne_mk (h 1) 2)
  show D.closedStrands cs + _ + _ = _
  rw [if_neg (ne_mk (h 0) 2), if_neg (by rw [h1]; exact ne_mk (h 1) 3), add_zero, add_zero]

end Straighten

/-- Two darts of one strand at a crossing are equal or opposite. -/
theorem eq_or_eq_opp {D : PD} {v w : D.Dart} (h : v.1 = w.1) (ho : D.isOver v = D.isOver w) :
    w = v ∨ w = D.opp v := by
  obtain ⟨c, i⟩ := v
  obtain ⟨c', j⟩ := w
  obtain rfl : c = c' := h
  rw [D.isOver_eq, D.isOver_eq] at ho
  have key : ∀ (t : Bool) (i j : ZMod 4), (decide (i = 1 ∨ i = 3) == t) =
      (decide (j = 1 ∨ j = 3) == t) → j = i ∨ j = i + 2 := by decide
  exact (key _ i j ho).imp (fun e => by rw [e]) fun e => by rw [e]; rfl

/-- Two darts of different strands at a crossing are neighbours. -/
theorem eq_rot_or_eq_rot {D : PD} {v w : D.Dart} (h : v.1 = w.1) (ho : D.isOver v ≠ D.isOver w) :
    w = D.rot v ∨ v = D.rot w := by
  obtain ⟨c, i⟩ := v
  obtain ⟨c', j⟩ := w
  obtain rfl : c = c' := h
  rw [D.isOver_eq, D.isOver_eq] at ho
  have key : ∀ (t : Bool) (i j : ZMod 4), (decide (i = 1 ∨ i = 3) == t) ≠
      (decide (j = 1 ∨ j = 3) == t) → j = i + 1 ∨ i = j + 1 := by decide
  exact (key _ i j ho).imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl

/-- Opposite darts are on the same strand. -/
private theorem isOver_opp' {D : PD} (v : D.Dart) : D.isOver (D.opp v) = D.isOver v := by
  obtain ⟨c, i⟩ := v
  show D.isOver (c, i + 2) = _
  rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]

/-- The sign of a crossing, read on a dart and the next one. -/
theorem sign_eq {D : PD} (o : D.Orientation) (v : D.Dart) :
    D.sign o v.1 = if (o.out v == o.out (D.rot v)) == D.isOver v then 1 else -1 := by
  obtain ⟨c, i⟩ := v
  have ho : ∀ i, o.out (c, i + 2) = !o.out (c, i) := fun i => o.out_opp (c, i)
  have key : ∀ (g : ZMod 4 → Bool), (∀ i, g (i + 2) = !g i) → ∀ (t : Bool) (i : ZMod 4),
      ((g 0 == g 1) != t) = ((g i == g (i + 1)) == (decide (i = 1 ∨ i = 3) == t)) := by decide
  simp only [PD.sign, PD.rot, D.isOver_eq]
  rw [key (fun j => o.out (c, j)) ho (D.oddOver c) i]

variable {P Y : PD} {o : P.Orientation} {o' : Y.Orientation} {f : P.Crossing → Y.Crossing}
  {d : Bool → P.Dart} {z : Bool → Bool → Y.Dart} {ov : Bool}

/-- Each of the two arcs passes through two different crossings. -/
theorem fst_ne (h : IsSubdivision o o' f d z ov) (b : Bool) : (z b false).1 ≠ (z b true).1 := by
  intro e
  obtain ⟨-, h1, h2, h3⟩ := h.chain b
  rcases eq_or_eq_opp e (by rw [h.over, h.over]) with e | e
  · rw [e, h2, e] at h3
    exact h.new b false _ (congrArg Prod.fst h3)
  · exact Y.edge_ne _ (h2.trans e)

/-- The other arc passes through the two crossings too. -/
theorem exists_fst_eq (h : IsSubdivision o o' f d z ov) (b i : Bool) :
    ∃ j, (z (!b) j).1 = (z b i).1 := by
  obtain ⟨b', j, hj⟩ := h.cover (Y.rot (z b i)) fun a => h.new b i a
  have ho : Y.isOver (Y.rot (z b i)) = !Y.isOver (z b i) := Y.isOver_rot _ _
  obtain rfl : b' = !b := by
    have h1 : Y.isOver (Y.rot (z b i)) = Y.isOver (z b' j) := by
      rcases hj with hj | hj
      · rw [hj]
      · rw [hj, isOver_opp']
    rw [ho, h.over, h.over] at h1
    revert h1
    cases b <;> cases b' <;> cases ov <;> decide
  refine ⟨j, ?_⟩
  rcases hj with hj | hj
  · exact (congrArg Prod.fst hj).symm
  · exact (congrArg Prod.fst hj).symm

/-- The end of the arc between the two new crossings on the strand `b`: at the first of them for
`i = false`, at the second for `i = true`. -/
def inner (z : Bool → Bool → Y.Dart) (b i : Bool) : Y.Dart := if i then z b i else Y.opp (z b i)

theorem inner_fst (b i : Bool) : (inner z b i).1 = (z b i).1 := by cases i <;> rfl

theorem edge_inner (h : IsSubdivision o o' f d z ov) (b i : Bool) :
    Y.edge (inner z b i) = inner z b !i := by
  have h2 := (h.chain b).2.2.1
  cases i
  · exact h2
  · exact (Y.edge_edge _ ▸ congrArg Y.edge h2).symm

theorem edge_opp_inner (h : IsSubdivision o o' f d z ov) (b i : Bool) :
    ∃ a : P.Dart, Y.edge (Y.opp (inner z b i)) = (f a.1, a.2) := by
  obtain ⟨-, h1, -, h3⟩ := h.chain b
  cases i
  · refine ⟨d b, ?_⟩
    show Y.edge (Y.opp (Y.opp (z b false))) = _
    rw [Y.opp_opp, ← h1, Y.edge_edge]
  · exact ⟨P.edge (d b), h3⟩

theorem exists_eq_inner (h : IsSubdivision o o' f d z ov) {w : Y.Dart} (hw : ∀ a, w.1 ≠ f a) :
    ∃ b i, w = inner z b i ∨ w = Y.opp (inner z b i) := by
  obtain ⟨b, i, hi⟩ := h.cover w hw
  refine ⟨b, i, ?_⟩
  cases i
  · refine hi.symm.imp id fun e => ?_
    show w = Y.opp (Y.opp _)
    rw [Y.opp_opp, e]
  · exact hi

theorem isOver_inner (h : IsSubdivision o o' f d z ov) (b i : Bool) :
    Y.isOver (inner z b i) = (b != ov) := by
  cases i
  · exact (isOver_opp' _).trans (h.over _ _)
  · exact h.over _ _

theorem out_inner (h : IsSubdivision o o' f d z ov) (b i : Bool) :
    o'.out (inner z b i) = !i := by
  obtain ⟨h0, h1, h2, -⟩ := h.chain b
  have e : o'.out (Y.opp (z b false)) = true := by
    rw [o'.out_opp, ← h1, o'.out_edge, h.out_old, h0]; rfl
  cases i
  · exact e
  · show o'.out (z b true) = false
    rw [← h2, o'.out_edge, e]; rfl

/-- The two ends of the arc between the new crossings on a strand are the two new crossings. -/
theorem fst_inner (h : IsSubdivision o o' f d z ov) (b i : Bool) :
    ((inner z b i).1 = (z false false).1 ∧ (inner z b !i).1 = (z false true).1) ∨
      ((inner z b i).1 = (z false true).1 ∧ (inner z b !i).1 = (z false false).1) := by
  simp only [inner_fst]
  have h0 := fst_ne h false
  cases b
  · cases i
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · have h1 := fst_ne h true
    obtain ⟨j, hj⟩ := exists_fst_eq h false false
    obtain ⟨k, hk⟩ := exists_fst_eq h false true
    cases i <;> cases j <;> cases k <;> simp_all

/-- With the second new crossing pulled straight, the arc that leaves the first one towards it
runs on to an old dart. -/
theorem straightened_inner (h : IsSubdivision o o' f d z ov) {b i : Bool}
    (h1 : (inner z b i).1 = (z false false).1) :
    Y.straightened [(z false true).1] (inner z b i) = Y.edge (Y.opp (inner z b !i)) := by
  have h0 := fst_ne h false
  have hv := edge_inner h b i
  obtain ⟨a', ha'⟩ := edge_opp_inner h b !i
  refine (straightened_cons_of_eq (cs := []) (fun e => h0 (h1.symm.trans e)) ?_ ?_).trans ?_
  · refine (congrArg Prod.fst hv).trans ?_
    rcases fst_inner h b i with h2 | h2
    · exact h2.2
    · exact absurd (h1.symm.trans h2.1) h0
  · show (Y.edge (Y.opp (Y.edge _))).1 ≠ _
    rw [hv, ha']
    exact (h.new false true _).symm
  · show Y.edge (Y.opp (Y.edge _)) = _
    rw [hv]

/-- An arc between old darts, or from an old dart to the first new crossing, does not change when
the second new crossing is pulled straight. -/
theorem straightened_of_ne (h : IsSubdivision o o' f d z ov) {b i : Bool}
    (h1 : (inner z b i).1 = (z false false).1) :
    Y.straightened [(z false true).1] (Y.opp (inner z b i)) = Y.edge (Y.opp (inner z b i)) := by
  obtain ⟨a, ha⟩ := edge_opp_inner h b i
  refine straightened_cons_of_ne (cs := []) (d := Y.opp (inner z b i))
    (fun e => fst_ne h false (h1.symm.trans e)) ?_
  show (Y.edge _).1 ≠ _
  rw [ha]
  exact (h.new false true _).symm

/-- The strands through the new crossings, pulled straight, join the ends of the old arcs. -/
theorem straightened_edge_opp_inner (h : IsSubdivision o o' f d z ov) (b i : Bool) :
    Y.straightened [(z false false).1, (z false true).1] (Y.edge (Y.opp (inner z b i))) =
      Y.edge (Y.opp (inner z b !i)) := by
  obtain ⟨a, ha⟩ := edge_opp_inner h b i
  obtain ⟨a', ha'⟩ := edge_opp_inner h b !i
  have hA : ∀ a j, f a ≠ (z false j).1 := fun a j e => h.new false j a e.symm
  rw [ha]
  exact straightened_pair (p := Y.opp (inner z b i)) (fst_ne h false) (hA _ _) (hA _ _)
    (by rw [← ha, Y.edge_edge]) (by rw [Y.opp_opp, edge_inner h]) (fst_inner h b i)
    (by rw [ha']; exact hA _ _) (by rw [ha']; exact hA _ _)

/-- No strand closes up at the new crossings. -/
theorem closedStrands_eq_zero (h : IsSubdivision o o' f d z ov) :
    Y.closedStrands [(z false false).1, (z false true).1] = 0 := by
  have h0 := fst_ne h false
  have hA : ∀ a j, f a ≠ (z false j).1 := fun a j e => h.new false j a e.symm
  have key : ∀ j i, (∃ b i', ((z false j).1, i) = inner z b i' ∨
      ((z false j).1, i) = Y.opp (inner z b i')) := fun j i =>
    exists_eq_inner h fun a e => hA a j e.symm
  have h1 : ∀ i, (Y.straightened [(z false true).1] ((z false false).1, i)).1 ≠
      (z false false).1 := fun i => by
    obtain ⟨b, i', e | e⟩ := key false i
    · obtain ⟨a, ha⟩ := edge_opp_inner h b !i'
      rw [e, straightened_inner h (congrArg Prod.fst e).symm, ha]
      exact hA _ _
    · obtain ⟨a, ha⟩ := edge_opp_inner h b i'
      rw [e, straightened_of_ne h (congrArg Prod.fst e).symm, ha]
      exact hA _ _
  have h2 : ∀ i, (Y.straightened [] ((z false true).1, i)).1 ≠ (z false true).1 := fun i => by
    show (Y.edge _).1 ≠ _
    obtain ⟨b, i', e | e⟩ := key true i
    · rw [e, edge_inner h]
      have e' := congrArg Prod.fst e
      rcases fst_inner h b i' with h3 | h3
      · exact absurd (h3.1.symm.trans e'.symm) h0
      · rw [h3.2]
        exact h0
    · obtain ⟨a, ha⟩ := edge_opp_inner h b i'
      rw [e, ha]
      exact hA _ _
  rw [closedStrands_cons h1, closedStrands_cons h2]
  rfl

/-- The strands of the old code are those of the new one pulled straight. -/
theorem straightened_old (h : IsSubdivision o o' f d z ov) (a : P.Dart) :
    Y.straightened [(z false false).1, (z false true).1] (f a.1, a.2) =
      (f (P.edge a).1, (P.edge a).2) := by
  have h1 : ∀ b, Y.edge (Y.opp (inner z b false)) = (f (d b).1, (d b).2) := fun b => by
    rw [← Y.edge_edge (f (d b).1, (d b).2), (h.chain b).2.1]
    exact congrArg Y.edge (Y.opp_opp _)
  have h2 : ∀ b, Y.edge (Y.opp (inner z b true)) = (f (P.edge (d b)).1, (P.edge (d b)).2) :=
    fun b => (h.chain b).2.2.2
  by_cases ha : ∃ b, a = d b
  · obtain ⟨b, rfl⟩ := ha
    rw [← h1, ← h2]
    exact straightened_edge_opp_inner h b false
  by_cases ha' : ∃ b, a = P.edge (d b)
  · obtain ⟨b, rfl⟩ := ha'
    rw [P.edge_edge, ← h1, ← h2]
    exact straightened_edge_opp_inner h b true
  have he : Y.edge (f a.1, a.2) = (f (P.edge a).1, (P.edge a).2) := by
    cases ho : o.out a
    · have h3 := h.edge_old (P.edge a) (by rw [o.out_edge, ho]; rfl)
        fun b e => ha' ⟨b, by rw [e, P.edge_edge]⟩
      rw [P.edge_edge] at h3
      rw [← h3, Y.edge_edge]
    · exact h.edge_old a ho fun b e => ha ⟨b, e.symm⟩
  have h3 : Y.straightened [(z false true).1] (f a.1, a.2) = (f (P.edge a).1, (P.edge a).2) :=
    (straightened_cons_of_ne (cs := []) (h.new false true _).symm (by
      show (Y.edge _).1 ≠ _
      rw [he]
      exact (h.new false true _).symm)).trans he
  rw [straightened_cons_of_ne (h.new false false _).symm (by
    rw [h3]; exact (h.new false false _).symm), h3]

/-- The code `P` is the code `Y` with the two new crossings erased. -/
theorem erasesVia (h : IsSubdivision o o' f d z ov) (hl : P.loops = Y.loops) :
    Y.ErasesVia [(z false false).1, (z false true).1] P f fun _ => 0 := by
  refine ⟨by rw [closedStrands_eq_zero h, hl, add_zero], h.inj, fun b => ⟨fun hb x e => ?_,
    fun hb => ?_⟩, fun x i => ?_, fun x i => ?_⟩
  · rcases List.mem_cons.1 hb with hb | hb
    · exact h.new false false x (hb.symm.trans e.symm)
    · exact h.new false true x ((List.mem_singleton.1 hb).symm.trans e.symm)
  · obtain ⟨b', i, e⟩ := exists_eq_inner h (w := (b, 0)) fun a e => hb a e.symm
    have e' : b = (inner z b' i).1 := by rcases e with e | e <;> exact congrArg Prod.fst e
    rw [e']
    rcases fst_inner h b' i with h1 | h1 <;> simp [h1.1]
  · rw [add_zero, add_zero]
    exact straightened_old h (x, i)
  · rw [add_zero]
    exact h.isOver_old (x, i)

/-- The arcs between the two new crossings bound a face with two sides exactly if these crossings
have opposite signs. -/
theorem exists_face_iff (h : IsSubdivision o o' f d z ov) :
    (∃ a b : Y.Dart, a.1 = (z false false).1 ∧ b.1 = (z false true).1 ∧ Y.edge (Y.rot a) = b ∧
      Y.edge (Y.rot b) = a ∧ Y.isOver a ≠ Y.isOver b) ↔
      Y.sign o' (z false false).1 + Y.sign o' (z false true).1 = 0 := by
  obtain ⟨j, hj⟩ := exists_fst_eq h false false
  have h0 := fst_ne h false
  have hj' : (inner z true j).1 = (z false false).1 := (inner_fst _ _).trans hj
  have hj2 : (inner z true !j).1 = (z false true).1 := by
    rcases fst_inner h true j with h1 | h1
    · exact h1.2
    · exact absurd (hj'.symm.trans h1.1) h0
  have hov : ∀ i i', Y.isOver (inner z false i) ≠ Y.isOver (inner z true i') := fun i i' => by
    rw [isOver_inner h, isOver_inner h]
    cases ov <;> decide
  have hx := eq_rot_or_eq_rot (v := inner z false false) (w := inner z true j) hj'.symm (hov _ _)
  have hy := eq_rot_or_eq_rot (v := inner z false true) (w := inner z true !j) hj2.symm (hov _ _)
  have ex : Y.edge (inner z true j) = inner z true !j := edge_inner h true j
  have ey : Y.edge (inner z true !j) = inner z true j := by
    rw [← ex, Y.edge_edge]
  -- the signs, according to the order of the strands
  have sign : ∀ b i b' i', inner z b' i' = Y.rot (inner z b i) →
      Y.sign o' (inner z b i).1 = if ((!i) == !i') == (b != ov) then 1 else -1 :=
    fun b i b' i' e => by rw [sign_eq, ← e, out_inner h, out_inner h, isOver_inner h]
  have hA : (inner z false false).1 = (z false false).1 := rfl
  have hB : (inner z false true).1 = (z false true).1 := rfl
  constructor
  · rintro ⟨a, b, ha, hb, hab, hba, -⟩
    have new : ∀ w : Y.Dart, (w.1 = (z false false).1 ∨ w.1 = (z false true).1) →
        ((Y.edge w).1 = (z false false).1 ∨ (Y.edge w).1 = (z false true).1) →
        ∃ b i, w = inner z b i := fun w hw hw' => by
      obtain ⟨b, i, e | e⟩ := exists_eq_inner h (w := w) fun a e => by
        rcases hw with h1 | h1
        · exact h.new false false a (h1.symm.trans e)
        · exact h.new false true a (h1.symm.trans e)
      · exact ⟨b, i, e⟩
      · obtain ⟨a, ha⟩ := edge_opp_inner h b i
        rw [e, ha] at hw'
        rcases hw' with h1 | h1
        · exact absurd h1.symm (h.new false false a.1)
        · exact absurd h1.symm (h.new false true a.1)
    have atA : ∀ {b i}, (inner z b i).1 = (z false false).1 →
        inner z b i = inner z false false ∨ inner z b i = inner z true j := fun {b i} e => by
      cases b
      · cases i
        · exact Or.inl rfl
        · exact absurd (e.symm.trans hB) h0
      · rcases Bool.eq_or_eq_not i j with rfl | rfl
        · exact Or.inr rfl
        · exact absurd (e.symm.trans hj2) h0
    have atB : ∀ {b i}, (inner z b i).1 = (z false true).1 →
        inner z b i = inner z false true ∨ inner z b i = inner z true !j := fun {b i} e => by
      cases b
      · cases i
        · exact absurd (hA.symm.trans e) h0
        · exact Or.inl rfl
      · rcases Bool.eq_or_eq_not i j with rfl | rfl
        · exact absurd (hj'.symm.trans e) h0
        · exact Or.inr rfl
    have rot_ne : ∀ w : Y.Dart, Y.rot w ≠ w := fun w e =>
      (by decide : ∀ i : ZMod 4, i + 1 ≠ i) w.2 (congrArg Prod.snd e)
    have ra : Y.rot a = inner z false false ∨ Y.rot a = inner z true j := by
      obtain ⟨b', i, e⟩ := new (Y.rot a) (Or.inl ha) (Or.inr (by rw [hab]; exact hb))
      exact e ▸ atA (e ▸ ha)
    have rb : Y.rot b = inner z false true ∨ Y.rot b = inner z true !j := by
      obtain ⟨b', i, e⟩ := new (Y.rot b) (Or.inr hb) (Or.inl (by rw [hba]; exact ha))
      exact e ▸ atB (e ▸ hb)
    rcases ra with ra | ra
    · have eb : b = inner z false true := by rw [← hab, ra, edge_inner h]; rfl
      have rb' : Y.rot b = inner z true !j := rb.resolve_left fun e => rot_ne b (e.trans eb.symm)
      have ea : a = inner z true j := by rw [← hba, rb', ey]
      have s1 := sign _ _ _ _ (show inner z false false = Y.rot (inner z true j) by rw [← ea, ra])
      have s2 := sign _ _ _ _
        (show inner z true (!j) = Y.rot (inner z false true) by rw [← eb, rb'])
      rw [← hj', ← hB, s1, s2]
      cases j <;> cases ov <;> decide
    · have eb : b = inner z true !j := by rw [← hab, ra, ex]
      have rb' : Y.rot b = inner z false true :=
        rb.resolve_right fun e => rot_ne b (e.trans eb.symm)
      have ea : a = inner z false false := by rw [← hba, rb', edge_inner h]; rfl
      have s1 := sign _ _ _ _ (show inner z true j = Y.rot (inner z false false) by rw [← ea, ra])
      have s2 := sign _ _ _ _ (show inner z false true = Y.rot (inner z true !j) by rw [← eb, rb'])
      rw [← hA, ← hj2, s1, s2]
      cases j <;> cases ov <;> decide
  · intro hs
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have s1 := sign _ _ _ _ hx
      have s2 := sign _ _ _ _ hy
      rw [← hA, ← hB, s1, s2] at hs
      exfalso
      revert hs
      cases j <;> cases ov <;> decide
    · exact ⟨_, _, hA, hj2, by rw [← hx, ex], by rw [← hy, edge_inner h]; rfl, hov _ _⟩
    · exact ⟨_, _, hj', hB, by rw [← hx, edge_inner h]; rfl, by rw [← hy, ey],
        (hov _ _).symm⟩
    · have s1 := sign _ _ _ _ hx
      have s2 := sign _ _ _ _ hy
      rw [← hj', ← hj2, s1, s2] at hs
      exfalso
      revert hs
      cases j <;> cases ov <;> decide

/-- **Two arcs passing through two new crossings of opposite signs** are the second Reidemeister
move. -/
theorem isOmega2 (h : IsSubdivision o o' f d z ov) (hl : P.loops = Y.loops)
    (hs : Y.sign o' (z false false).1 + Y.sign o' (z false true).1 = 0) : P.IsOmega2 Y := by
  obtain ⟨a, b, ha, hb, hab, hba, hov⟩ := (exists_face_iff h).2 hs
  refine ⟨Or.inl ⟨a, b, ?_, hab, hba, hov, f, fun _ => 0, ?_⟩, sameGenus P Y⟩
  · rw [ha, hb]; exact fst_ne h false
  · rw [ha, hb]; exact erasesVia h hl

/-- **A second move between two different arcs is of this form.**  Let the code `Y` be the code `P`
with one strand pushed over another, without a change of labels or directions, and let the four
arcs that leave the two new crossings for the outside end at old crossings.  Then the two strands
are two different arcs of `P` which pass through the two new crossings. -/
theorem exists_isSubdivision {a b : Y.Dart} (hne : a.1 ≠ b.1) (hab : Y.edge (Y.rot a) = b)
    (hba : Y.edge (Y.rot b) = a) (hov : Y.isOver a ≠ Y.isOver b)
    (he : Y.ErasesVia [a.1, b.1] P f fun _ => 0) (hout : ∀ a, o'.out (f a.1, a.2) = o.out a)
    (hfar : ∀ w ∈ [Y.opp a, Y.opp (Y.rot a), Y.opp b, Y.opp (Y.rot b)], ∃ x, f x = (Y.edge w).1) :
    ∃ d z ov, IsSubdivision o o' f d z ov := by
  obtain ⟨-, hinj, hrange, hedge, hover⟩ := he
  simp only [add_zero] at hedge hover
  have hA : ∀ x, f x ≠ a.1 := (hrange a.1).1 (by simp)
  have hB : ∀ x, f x ≠ b.1 := (hrange b.1).1 (by simp)
  -- the ends of the two inner arcs
  let x : Bool → Y.Dart := fun s => if s then a else Y.rot a
  let y : Bool → Y.Dart := fun s => if s then Y.rot b else b
  have hxA : ∀ s, (x s).1 = a.1 := fun s => by cases s <;> rfl
  have hyB : ∀ s, (y s).1 = b.1 := fun s => by cases s <;> rfl
  have hxy : ∀ s, Y.edge (x s) = y s := fun s => by
    cases s
    · exact hab
    · exact (by rw [← hba, Y.edge_edge] : Y.edge a = Y.rot b)
  have hyx : ∀ s, Y.edge (y s) = x s := fun s => by rw [← hxy, Y.edge_edge]
  have hfx : ∀ s, ∃ c, f c = (Y.edge (Y.opp (x s))).1 := fun s => hfar _ (by cases s <;> simp [x])
  have hfy : ∀ s, ∃ c, f c = (Y.edge (Y.opp (y s))).1 := fun s => hfar _ (by cases s <;> simp [y])
  have hrot : ∀ w : Y.Dart, Y.isOver (Y.rot w) = !Y.isOver w := fun w => Y.isOver_rot _ _
  have hov' : Y.isOver a = !Y.isOver b := by
    revert hov
    cases Y.isOver a <;> cases Y.isOver b <;> decide
  have hox : ∀ s, Y.isOver (x s) = (s != Y.isOver b) := fun s => by
    cases s
    · show Y.isOver (Y.rot a) = _
      rw [hrot, hov']
      cases Y.isOver b <;> rfl
    · show Y.isOver a = _
      rw [hov']
      cases Y.isOver b <;> rfl
  have hoy : ∀ s, Y.isOver (y s) = (s != Y.isOver b) := fun s => by
    cases s
    · show Y.isOver b = _
      cases Y.isOver b <;> rfl
    · show Y.isOver (Y.rot b) = _
      rw [hrot]
      cases Y.isOver b <;> rfl
  -- the darts at which the strands arrive
  let z : Bool → Bool → Y.Dart := fun s i =>
    if o'.out (x s) then (if i then y s else Y.opp (x s)) else (if i then x s else Y.opp (y s))
  have hz : ∀ s, (o'.out (x s) = true ∧ z s false = Y.opp (x s) ∧ z s true = y s) ∨
      (o'.out (y s) = true ∧ z s false = Y.opp (y s) ∧ z s true = x s) := fun s => by
    cases ho : o'.out (x s)
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [← hxy, o'.out_edge, ho]; rfl
      · simp [z, ho]
      · simp [z, ho]
    · exact Or.inl ⟨rfl, by simp [z, ho], by simp [z, ho]⟩
  have hz1 : ∀ s, Y.edge (Y.opp (z s false)) = z s true := fun s => by
    rcases hz s with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;> rw [e1, e2, Y.opp_opp]
    · exact hxy s
    · exact hyx s
  have hz0 : ∀ s, o'.out (z s false) = false := fun s => by
    rcases hz s with ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩ <;> rw [e1, o'.out_opp, e0] <;> rfl
  have hzf : ∀ s, (∃ c, f c = (Y.edge (z s false)).1) ∧
      ∃ c, f c = (Y.edge (Y.opp (z s true))).1 := fun s => by
    rcases hz s with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨hfx s, hfy s⟩
    · exact ⟨hfy s, hfx s⟩
  have hzc : ∀ s, ((z s false).1 = a.1 ∧ (z s true).1 = b.1) ∨
      ((z s false).1 = b.1 ∧ (z s true).1 = a.1) := fun s => by
    rcases hz s with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;> rw [e1, e2]
    · exact Or.inl ⟨hxA s, hyB s⟩
    · exact Or.inr ⟨hyB s, hxA s⟩
  have hzo : ∀ s i, Y.isOver (z s i) = (s != Y.isOver b) := fun s i => by
    rcases hz s with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;> cases i <;>
      simp only [e1, e2, isOver_opp', hox, hoy]
  have hcov : ∀ v : Y.Dart, (v.1 = a.1 ∨ v.1 = b.1) → ∃ s i, v = z s i ∨ v = Y.opp (z s i) := by
    have hx : ∀ v s, v = x s ∨ v = Y.opp (x s) → ∃ s i, v = z s i ∨ v = Y.opp (z s i) :=
      fun v s hv => by
        rcases hz s with ⟨-, e1, -⟩ | ⟨-, -, e2⟩
        · refine ⟨s, false, ?_⟩
          rw [e1, Y.opp_opp]
          exact hv.symm
        · refine ⟨s, true, ?_⟩
          rw [e2]
          exact hv
    have hy : ∀ v s, v = y s ∨ v = Y.opp (y s) → ∃ s i, v = z s i ∨ v = Y.opp (z s i) :=
      fun v s hv => by
        rcases hz s with ⟨-, -, e2⟩ | ⟨-, e1, -⟩
        · refine ⟨s, true, ?_⟩
          rw [e2]
          exact hv
        · refine ⟨s, false, ?_⟩
          rw [e1, Y.opp_opp]
          exact hv.symm
    have hs : ∀ v, ∃ s, (s != Y.isOver b) = Y.isOver v := fun v => by
      cases Y.isOver v <;> cases Y.isOver b <;> decide
    intro v hv
    obtain ⟨s, hs⟩ := hs v
    rcases hv with hv | hv
    · exact hx v s (eq_or_eq_opp ((hxA s).trans hv.symm) ((hox s).trans hs))
    · exact hy v s (eq_or_eq_opp ((hyB s).trans hv.symm) ((hoy s).trans hs))
  have hnew : ∀ s i w, (z s i).1 ≠ f w := fun s i w e => by
    rcases hzc s with h1 | h1 <;> cases i
    · exact hA w (e.symm.trans h1.1)
    · exact hB w (e.symm.trans h1.2)
    · exact hB w (e.symm.trans h1.1)
    · exact hA w (e.symm.trans h1.2)
  choose c hc using fun s => (hzf s).1
  have hd : ∀ s, ((f (c s), (Y.edge (z s false)).2) : Y.Dart) = Y.edge (z s false) := fun s =>
    Prod.ext (hc s) rfl
  refine ⟨fun s => (c s, (Y.edge (z s false)).2), z, Y.isOver b, hinj, hout, fun a => hover a.1 a.2,
    fun w hw hwd => ?_, fun s => ⟨?_, ?_, hz1 s, ?_⟩, fun e => ?_, hnew, hzo, fun w hw => ?_⟩
  · have h1 : ∀ v : Y.Dart, (v.1 = a.1 ∨ v.1 = b.1) → Y.edge (f w.1, w.2) ≠ v := fun v hv e => by
      obtain ⟨s, i, hi⟩ := hcov v hv
      have e' : Y.edge v = (f w.1, w.2) := by rw [← e, Y.edge_edge]
      cases i <;> rcases hi with rfl | rfl
      · refine hwd s (Prod.ext (hinj ?_) ?_)
        · exact (hc s).trans (congrArg Prod.fst e')
        · exact (congrArg (fun v : Y.Dart => v.2) e' :)
      · exact hnew s true w.1 (congrArg Prod.fst ((hz1 s).symm.trans e'))
      · rw [← hz1, Y.edge_edge] at e'
        exact hnew s false w.1 (congrArg Prod.fst e')
      · have h2 := o'.out_edge (f w.1, w.2)
        rw [e, o'.out_opp, ← hz1, o'.out_edge, o'.out_opp, hz0, hout w, hw] at h2
        exact absurd h2 (by decide)
    have h2 : ∀ v : Y.Crossing, (v = a.1 ∨ v = b.1) → (Y.edge (f w.1, w.2)).1 ≠ v := fun v hv e =>
      h1 _ (by rw [e]; exact hv) rfl
    have h3 : Y.straightened [b.1] (f w.1, w.2) = Y.edge (f w.1, w.2) :=
      straightened_cons_of_ne (cs := []) (hB _) (h2 _ (Or.inr rfl))
    refine Eq.trans ?_ (hedge w.1 w.2)
    rw [straightened_cons_of_ne (hA _) (by rw [h3]; exact h2 _ (Or.inl rfl)), h3]
  · rw [← hout]
    show o'.out (f (c s), _) = true
    rw [hd, o'.out_edge, hz0]
    rfl
  · show Y.edge (f (c s), _) = _
    rw [hd, Y.edge_edge]
  · rw [← hedge]
    show _ = Y.straightened _ (f (c s), (Y.edge (z s false)).2)
    obtain ⟨c', hc'⟩ := (hzf s).2
    refine (straightened_pair hne (hA _) (hB _) (p := z s false) (q := z s true) ?_ (hz1 s) (hzc s)
      ?_ ?_).symm
    · rw [hd, Y.edge_edge]
    · rw [← hc']; exact hA _
    · rw [← hc']; exact hB _
  · have e1 : Y.edge (z false false) = Y.edge (z true false) :=
      (hd false).symm.trans
        ((congrArg (fun w : P.Dart => ((f w.1, w.2) : Y.Dart)) e).trans (hd true))
    have e2 := hzo false false
    rw [← Y.edge_edge (z false false), e1, Y.edge_edge, hzo] at e2
    revert e2
    cases Y.isOver b <;> decide
  · exact hcov w (by simpa using (hrange w.1).2 fun x e => hw x e.symm)

end Published2.Links.Diagram
