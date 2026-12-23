/-
Quandle colourings of a closed braid diagram and the Hurwitz action.
-/
import Canon.Diagram.QuandleCocycle
import Canon.Lemmas.Braid.ClosureDiagram.FoxColouring
import Canon.Published3.Braid.HurwitzAction

/-!
# Quandle colourings of a closed braid

Direct the strands of the closure of a braid word upwards, from the last letter to the first.  A
colouring of the closure diagram by a quandle is determined by the colours of the `n` strands at the
top of the braid, and the tuples of colours that occur there are those that the Hurwitz action of
the braid fixes.

## Main definitions

* `Braid.upwardOrientation w`: the orientation of the closure diagram against the braid.
* `Braid.quandleColouringEquiv w`: colourings as fixed tuples.
-/

open Quandles Published3

namespace Braid

variable {n : ℕ} {X : Type*} [Quandle X] {w : List (Fin (n - 1) × Bool)}

/-- The orientation of the closed braid diagram in which every strand runs up the braid. -/
def upwardOrientation (w : List (Fin (n - 1) × Bool)) : (closureDiagram w).Orientation where
  out d := !(closureOrientation w).out d
  out_edge d := by rw [(closureOrientation w).out_edge]
  out_opp d := by rw [(closureOrientation w).out_opp]
  loopDir i := !(closureOrientation w).loopDir i

/-- The colours of the strand positions at the level `k` of a braid word that ends at the bottom
with the colours `x`: the Hurwitz moves of the letters from the letter `k` on, applied to `x`. -/
def levelTuple (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) (k : ℕ) : Fin n → X :=
  ((w.drop k).map fun a => cond a.2 (hurwitzMove X a.1) (hurwitzMove X a.1)⁻¹).prod x

theorem levelTuple_zero (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) :
    levelTuple w x 0 = hurwitzAction n X (BraidGroup.mk n (FreeGroup.mk w)) x := by
  rw [hurwitzAction, BraidGroup.lift_mk, FreeGroup.lift_mk]
  rfl

theorem levelTuple_of_le (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) {k : ℕ}
    (hk : w.length ≤ k) : levelTuple w x k = x := by
  unfold levelTuple
  rw [List.drop_of_length_le hk, List.map_nil, List.prod_nil, Equiv.Perm.one_apply]

theorem levelTuple_of_true (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = true) :
    levelTuple w x k = hurwitzMove X (w.get ⟨k, hk⟩).1 (levelTuple w x (k + 1)) := by
  have hb' : w[k].2 = true := hb
  unfold levelTuple
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hb',
    cond_true]
  rfl

theorem levelTuple_of_false (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = false) :
    levelTuple w x k = (hurwitzMove X (w.get ⟨k, hk⟩).1)⁻¹ (levelTuple w x (k + 1)) := by
  have hb' : w[k].2 = false := hb
  unfold levelTuple
  rw [List.drop_eq_getElem_cons hk, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hb',
    cond_false]
  rfl

/-- The colours do not change, at a position, across a letter that does not cross there. -/
theorem levelTuple_succ (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) {q : Fin n} {k : ℕ}
    (hk : k < w.length) (h : ¬ Touches w q.val ⟨k, hk⟩) :
    levelTuple w x k q = levelTuple w x (k + 1) q := by
  have h1 : q.val ≠ (w.get ⟨k, hk⟩).1.val := fun e => h (Or.inl e)
  have h2 : q.val ≠ (w.get ⟨k, hk⟩).1.val + 1 := fun e => h (Or.inr e)
  cases hb : (w.get ⟨k, hk⟩).2
  · rw [levelTuple_of_false w x hk hb]
    exact (if_neg h1).trans (if_neg h2)
  · rw [levelTuple_of_true w x hk hb]
    exact (if_neg h1).trans (if_neg h2)

theorem levelTuple_eq_of_not_touches (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) {q : Fin n}
    {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m : Fin w.length, a ≤ m.val → m.val < b → ¬ Touches w q.val m) :
    levelTuple w x a q = levelTuple w x b q :=
  level_eq_of_not_touches (u := levelTuple w x) (fun _ hk _ hq => levelTuple_succ w x hk hq)
    (fun k hk => by rw [levelTuple_of_le w x hk, levelTuple_of_le w x (by omega)]) hab h

/-- Above a generator. -/
theorem levelTuple_true (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = true) :
    levelTuple w x k (Burau.lo (w.get ⟨k, hk⟩).1) =
        levelTuple w x (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) ◃
          levelTuple w x (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) ∧
      levelTuple w x k (Burau.hi (w.get ⟨k, hk⟩).1) =
        levelTuple w x (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) := by
  rw [levelTuple_of_true w x hk hb]
  exact ⟨if_pos rfl, (if_neg (by simp [Burau.hi])).trans (if_pos rfl)⟩

/-- Above the inverse of a generator. -/
theorem levelTuple_false (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) {k : ℕ}
    (hk : k < w.length) (hb : (w.get ⟨k, hk⟩).2 = false) :
    levelTuple w x k (Burau.lo (w.get ⟨k, hk⟩).1) =
        levelTuple w x (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) ∧
      levelTuple w x k (Burau.hi (w.get ⟨k, hk⟩).1) =
        levelTuple w x (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) ◃⁻¹
          levelTuple w x (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) := by
  rw [levelTuple_of_false w x hk hb]
  exact ⟨if_pos rfl, (if_neg (by simp [Burau.hi])).trans (if_pos rfl)⟩

/-- The rule at the crossing of a letter for the colours `f` of its four darts, the strands running
upwards: at a generator the strand through the darts `1` and `3` is the over strand, at the inverse
of a generator the strand through `0` and `2`. -/
def UpwardRule (b : Bool) (f : ZMod 4 → X) : Prop :=
  cond b (f 3 = f 1 ∧ f 2 = f 1 ◃ f 0) (f 2 = f 0 ∧ f 3 = f 2 ◃ f 1)

/-- With the strands running upwards, the under strand starts on the right of the over strand: at
the dart `0` for a generator and at the dart `1` for the inverse of a generator. -/
theorem rightUnderDart_upward (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    (closureDiagram w).rightUnderDart (upwardOrientation w) j = (j, cond (w.get j).2 0 1) := by
  have h1 : (closureDiagram w).oddOver j = (w.get j).2 := by
    change (true == (w.get j).2) = (w.get j).2
    cases (w.get j).2 <;> rfl
  unfold Diagram.PD.rightUnderDart
  rw [h1]
  cases (w.get j).2 <;> rfl

/-- The rules of a quandle colouring at the crossing of a letter. -/
theorem upwardRule_iff (f : Fin w.length × ZMod 4 → X) (j : Fin w.length) :
    ((∀ s : ZMod 4, (closureDiagram w).isOver (j, s) = true → f (j, s + 2) = f (j, s)) ∧
        f (j, cond (w.get j).2 0 1 + 2) =
          f (j, cond (w.get j).2 0 1 + 1) ◃ f (j, cond (w.get j).2 0 1)) ↔
      UpwardRule (w.get j).2 fun s => f (j, s) := by
  have ho (s : ZMod 4) : (closureDiagram w).isOver (j, s) =
      (decide (s = 1 ∨ s = 3) == (w.get j).2) := rfl
  have key : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  have e0 : (0 : ZMod 4) + 2 = 2 := by decide
  have e1 : (1 : ZMod 4) + 2 = 3 := by decide
  have e2 : (2 : ZMod 4) + 2 = 0 := by decide
  have e3 : (3 : ZMod 4) + 2 = 1 := by decide
  have r0 : (0 : ZMod 4) + 1 = 1 := by decide
  have r1 : (1 : ZMod 4) + 1 = 2 := by decide
  simp only [ho, UpwardRule]
  cases (w.get j).2
  · simp only [cond_false, e1, r1]
    refine and_congr_left' ⟨fun h => e0 ▸ h 0 (by decide), fun h s hs => ?_⟩
    rcases key s with rfl | rfl | rfl | rfl
    · rw [e0, h]
    · exact absurd hs (by decide)
    · rw [e2, h]
    · exact absurd hs (by decide)
  · simp only [cond_true, e0, r0]
    refine and_congr_left' ⟨fun h => e1 ▸ h 1 (by decide), fun h s hs => ?_⟩
    rcases key s with rfl | rfl | rfl | rfl
    · exact absurd hs (by decide)
    · rw [e1, h]
    · exact absurd hs (by decide)
    · rw [e3, h]

/-- The colouring of the darts of the closure diagram by the tuples of the levels. -/
def tupleColour (w : List (Fin (n - 1) × Bool)) (x : Fin n → X) (d : Fin w.length × ZMod 4) : X :=
  levelTuple w x (dartLevel w d) ⟨dartPosition w d, dartPosition_lt w d⟩

theorem tupleColour_above (x : Fin n → X) {q : Fin n} {j : Fin w.length}
    (h : Touches w q.val j) :
    tupleColour w x (j, dartAt w j q.val false) = levelTuple w x j.val q := by
  have hlow : ¬ (dartAt w j q.val false = 0 ∨ dartAt w j q.val false = 3) := by
    rw [dartAt_below_iff]
    simp
  have hpos : dartPosition w (j, dartAt w j q.val false) = q.val :=
    dartPosition_dartAt w ((mem_lettersAt w q.val j).2 h) false
  unfold tupleColour dartLevel
  rw [if_neg hlow]
  congr 1
  exact Fin.ext hpos

theorem tupleColour_below (x : Fin n → X) {q : Fin n} {j : Fin w.length}
    (h : Touches w q.val j) :
    tupleColour w x (j, dartAt w j q.val true) = levelTuple w x (j.val + 1) q := by
  have hlow : dartAt w j q.val true = 0 ∨ dartAt w j q.val true = 3 :=
    (dartAt_below_iff w j q.val true).2 rfl
  have hpos : dartPosition w (j, dartAt w j q.val true) = q.val :=
    dartPosition_dartAt w ((mem_lettersAt w q.val j).2 h) true
  unfold tupleColour dartLevel
  rw [if_pos hlow]
  congr 1
  exact Fin.ext hpos

/-- The colouring by the tuples of the levels satisfies the rule at every crossing. -/
theorem upwardRule_tupleColour (x : Fin n → X) (j : Fin w.length) :
    UpwardRule (w.get j).2 fun s => tupleColour w x (j, s) := by
  have hlo : Touches w (Burau.lo (w.get j).1).val j := Or.inl rfl
  have hhi : Touches w (Burau.hi (w.get j).1).val j := Or.inr rfl
  have c0 := tupleColour_below x hhi
  have c1 := tupleColour_above x hhi
  have c2 := tupleColour_above x hlo
  have c3 := tupleColour_below x hlo
  rw [dartAt_hi_true] at c0
  rw [dartAt_hi_false] at c1
  rw [dartAt_lo_false] at c2
  rw [dartAt_lo_true] at c3
  simp only [UpwardRule, c0, c1, c2, c3]
  cases hb : (w.get j).2
  · obtain ⟨h1, h2⟩ := levelTuple_false w x j.isLt hb
    exact ⟨h1, by rw [h1, h2, Rack.right_inv]⟩
  · obtain ⟨h1, h2⟩ := levelTuple_true w x j.isLt hb
    exact ⟨h2.symm, by rw [h1, h2]⟩

/-- When the Hurwitz action of the braid fixes the tuple at the bottom, the colouring by the tuples
of the levels is constant along the arcs of the closure diagram. -/
theorem tupleColour_closureEdge {x : Fin n → X} (hx : levelTuple w x 0 = x)
    (d : Fin w.length × ZMod 4) : tupleColour w x (closureEdge w d) = tupleColour w x d := by
  obtain ⟨r, j, k, hj, hnext, hd⟩ := exists_below_or_above w d
  have hr : r < n := lt_of_touches hj
  have key : tupleColour w x (j, dartAt w j r true) = tupleColour w x (k, dartAt w k r false) := by
    refine (tupleColour_below x (q := ⟨r, hr⟩) hj).trans
      (Eq.trans ?_ (tupleColour_above x (q := ⟨r, hr⟩) hnext.1).symm)
    obtain ⟨-, ⟨hjk, hbetween⟩ | ⟨hkj, hafter, hbefore⟩⟩ := hnext
    · exact levelTuple_eq_of_not_touches w x (Nat.succ_le_of_lt hjk) fun m h1 h2 =>
        hbetween m h1 h2
    · rw [levelTuple_eq_of_not_touches w x (a := j.val + 1) (b := w.length) (by omega)
        fun m h1 _ => hafter m h1, levelTuple_of_le w x le_rfl]
      exact (congrFun hx _).symm.trans
        (levelTuple_eq_of_not_touches w x (Nat.zero_le _) fun m _ h2 => hbefore m h2)
  rcases hd with rfl | rfl
  · rw [closureEdge_below hj hnext]
    exact key.symm
  · rw [closureEdge_above hj hnext]
    exact key

/-- The colours of the levels of a colouring of the darts are the tuples of the levels. -/
theorem levelColour_eq_levelTuple {z : Fin w.length × ZMod 4 → X}
    (hz : ∀ d, z (closureEdge w d) = z d)
    (hrule : ∀ j : Fin w.length, UpwardRule (w.get j).2 fun s => z (j, s)) (g : Fin n → X) (k : ℕ) :
    levelColour w z (levelColour w z g 0) k = levelTuple w (levelColour w z g 0) k := by
  induction k using level_induction (L := w.length) with
  | hL k hk => rw [levelColour_of_le _ _ _ hk, levelTuple_of_le _ _ hk]
  | hstep k hk ih =>
    have hlo : Touches w (Burau.lo (w.get ⟨k, hk⟩).1).val ⟨k, hk⟩ := Or.inl rfl
    have hhi : Touches w (Burau.hi (w.get ⟨k, hk⟩).1).val ⟨k, hk⟩ := Or.inr rfl
    have b3 : levelTuple w (levelColour w z g 0) (k + 1) (Burau.lo (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 3) := by
      rw [← ih]
      exact (levelColour_below hz g (j := ⟨k, hk⟩) hlo).trans (by rw [dartAt_lo_true])
    have b0 : levelTuple w (levelColour w z g 0) (k + 1) (Burau.hi (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 0) := by
      rw [← ih]
      exact (levelColour_below hz g (j := ⟨k, hk⟩) hhi).trans (by rw [dartAt_hi_true])
    have a2 : levelColour w z (levelColour w z g 0) k (Burau.lo (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 2) :=
      (levelColour_of_touches z _ (j := ⟨k, hk⟩) hlo).trans (by rw [dartAt_lo_false])
    have a1 : levelColour w z (levelColour w z g 0) k (Burau.hi (w.get ⟨k, hk⟩).1) =
        z (⟨k, hk⟩, 1) :=
      (levelColour_of_touches z _ (j := ⟨k, hk⟩) hhi).trans (by rw [dartAt_hi_false])
    have hr := hrule ⟨k, hk⟩
    rw [UpwardRule] at hr
    funext q
    by_cases h1 : q = Burau.lo (w.get ⟨k, hk⟩).1
    · rw [h1, a2]
      cases hb : (w.get ⟨k, hk⟩).2
      · rw [hb, cond_false] at hr
        rw [(levelTuple_false w _ hk hb).1, b0]
        exact hr.1
      · rw [hb, cond_true] at hr
        rw [(levelTuple_true w _ hk hb).1, b3, b0, hr.1]
        exact hr.2
    · by_cases h2 : q = Burau.hi (w.get ⟨k, hk⟩).1
      · rw [h2, a1]
        cases hb : (w.get ⟨k, hk⟩).2
        · rw [hb, cond_false] at hr
          rw [(levelTuple_false w _ hk hb).2, b0, b3, hr.2, hr.1, Rack.left_inv]
        · rw [hb, cond_true] at hr
          rw [(levelTuple_true w _ hk hb).2, b3]
          exact hr.1.symm
      · have hq : ¬ Touches w q.val ⟨k, hk⟩ := by
          rintro (h | h)
          · exact h1 (Fin.ext h)
          · exact h2 (Fin.ext h)
        rw [levelColour_succ _ _ hk hq, levelTuple_succ w _ hk hq, ih]

section Colouring

variable (c : (closureDiagram w).QuandleColouring (upwardOrientation w) X)

/-- The colours of the darts, as a function of the letters and the four darts of their crossings. -/
def quandleDarts : Fin w.length × ZMod 4 → X := c.dart

theorem quandleDarts_closureEdge (d : Fin w.length × ZMod 4) :
    quandleDarts c (closureEdge w d) = quandleDarts c d := c.dart_edge d

theorem upwardRule_quandleDarts (j : Fin w.length) :
    UpwardRule (w.get j).2 fun s => quandleDarts c (j, s) := by
  refine (upwardRule_iff (quandleDarts c) j).1 ⟨fun s hs => c.dart_opp (j, s) hs, ?_⟩
  have h := c.dart_act j
  rw [rightUnderDart_upward] at h
  exact h

open Classical in
/-- The colours of the components without crossings at their strand positions, and the colour of
some dart at the other positions. -/
noncomputable def quandleLoops (q : Fin n) : X :=
  if h : ∀ j, ¬ Touches w q.val j then c.loop (loopEquiv w ⟨q, h⟩)
  else quandleDarts c ((_root_.not_forall_not.1 h).choose, 0)

/-- The colours of the `n` strands at the top of the braid. -/
noncomputable def topTuple : Fin n → X := levelColour w (quandleDarts c) (quandleLoops c) 0

theorem levelColour_topTuple (k : ℕ) :
    levelColour w (quandleDarts c) (topTuple c) k = levelTuple w (topTuple c) k :=
  levelColour_eq_levelTuple (quandleDarts_closureEdge c) (upwardRule_quandleDarts c)
    (quandleLoops c) k

theorem levelTuple_zero_topTuple : levelTuple w (topTuple c) 0 = topTuple c := by
  rw [← levelColour_topTuple c 0]
  exact levelColour_levelColour_zero w (quandleDarts c) (quandleLoops c)

end Colouring

/-- The colouring of the closure diagram whose strands have the colours `x` at the top of the braid,
for a tuple `x` that the braid fixes. -/
noncomputable def colouringOfFixed (x : Fin n → X) (hx : levelTuple w x 0 = x) :
    (closureDiagram w).QuandleColouring (upwardOrientation w) X where
  dart := tupleColour w x
  loop i := x ((loopEquiv w).symm i).1
  dart_edge := tupleColour_closureEdge hx
  dart_opp d hd :=
    ((upwardRule_iff (tupleColour w x) d.1).2 (upwardRule_tupleColour x d.1)).1 d.2 hd
  dart_act j := by
    have h := ((upwardRule_iff (tupleColour w x) j).2 (upwardRule_tupleColour x j)).2
    have e := rightUnderDart_upward w j
    generalize (closureDiagram w).rightUnderDart (upwardOrientation w) j = d at e ⊢
    subst e
    exact h

theorem colouringOfFixed_topTuple
    (c : (closureDiagram w).QuandleColouring (upwardOrientation w) X)
    (hx : levelTuple w (topTuple c) 0 = topTuple c) : colouringOfFixed (topTuple c) hx = c := by
  apply Diagram.PD.QuandleColouring.ext
  · funext d
    change tupleColour w (topTuple c) d = quandleDarts c d
    obtain ⟨j, q, b, hj, rfl⟩ := exists_eq_dartAt w d
    cases b
    · rw [tupleColour_above _ hj, ← levelColour_topTuple c j.val, levelColour_of_touches _ _ hj]
    · rw [tupleColour_below _ hj, ← levelColour_topTuple c (j.val + 1)]
      exact levelColour_below (quandleDarts_closureEdge c) (quandleLoops c) hj
  · funext i
    change topTuple c ((loopEquiv w).symm i).1 = c.loop i
    have h := ((loopEquiv w).symm i).2
    unfold topTuple
    rw [levelColour_eq_of_not_touches (quandleDarts c) (quandleLoops c) (Nat.zero_le w.length)
      fun m _ _ => h m, levelColour_of_le _ _ _ le_rfl]
    unfold quandleLoops
    rw [dif_pos h]
    congr 1
    exact (loopEquiv w).apply_symm_apply i

theorem topTuple_colouringOfFixed (x : Fin n → X) (hx : levelTuple w x 0 = x) :
    topTuple (colouringOfFixed x hx) = x := by
  funext q
  have hd : quandleDarts (colouringOfFixed x hx) = tupleColour w x := rfl
  unfold topTuple
  rw [hd]
  by_cases h : ∀ j, ¬ Touches w q.val j
  · rw [levelColour_eq_of_not_touches _ _ (Nat.zero_le w.length) fun m _ _ => h m,
      levelColour_of_le _ _ _ le_rfl]
    unfold quandleLoops
    rw [dif_pos h]
    change x ((loopEquiv w).symm (loopEquiv w ⟨q, h⟩)).1 = x q
    rw [Equiv.symm_apply_apply]
  · have key : ∀ k, (∃ m : Fin w.length, k ≤ m.val ∧ Touches w q.val m) →
        levelColour w (tupleColour w x) (quandleLoops (colouringOfFixed x hx)) k q =
          levelTuple w x k q := by
      intro k
      induction k using level_induction (L := w.length) with
      | hL k hk =>
        rintro ⟨m, hm, -⟩
        exact absurd m.isLt (by omega)
      | hstep k hk ih =>
        rintro ⟨m, hm, hmq⟩
        by_cases hq : Touches w q.val ⟨k, hk⟩
        · rw [levelColour_of_touches _ _ (j := ⟨k, hk⟩) hq, tupleColour_above x hq]
        · rw [levelColour_succ _ _ hk hq, levelTuple_succ w x hk hq]
          refine ih ⟨m, ?_, hmq⟩
          by_contra hcon
          have hmk : m = ⟨k, hk⟩ := Fin.ext (show m.val = k by omega)
          exact hq (hmk ▸ hmq)
    obtain ⟨j, hj⟩ := not_forall_not.1 h
    exact (key 0 ⟨j, Nat.zero_le _, hj⟩).trans (congrFun hx q)

/-- **Quandle colourings of a closed braid.**  With the strands directed upwards, the colourings of
the closure diagram of a braid word by a quandle are the tuples of colours that the Hurwitz action
of the braid fixes. -/
noncomputable def quandleColouringEquiv (X : Type*) [Quandle X] (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).QuandleColouring (upwardOrientation w) X ≃
      {x : Fin n → X // hurwitzAction n X (BraidGroup.mk n (FreeGroup.mk w)) x = x} where
  toFun c := ⟨topTuple c, (levelTuple_zero w (topTuple c)).symm.trans (levelTuple_zero_topTuple c)⟩
  invFun x := colouringOfFixed x.1 ((levelTuple_zero w x.1).trans x.2)
  left_inv c := colouringOfFixed_topTuple c _
  right_inv x := Subtype.ext (topTuple_colouringOfFixed x.1 _)

end Braid
