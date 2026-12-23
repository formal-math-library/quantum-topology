/-
The doubled code of a knot code with the circle of a disc, and its value.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.CircleInsert
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubleCircle

/-!
# The value of a doubled code with the circle

Erasing the circle from the doubled code of a knot code with the circle of a disc leaves the
2-cable of the knot code and one component without crossings, so its value is `δ` times the value
of the cable.

## Main definitions

* `Diagram.PD.DiscMutation.doubleLift`: the crossings of the cable among those of the doubled
  code.

## Main statements

* `Diagram.PD.DiscMutation.cableCoord_doubleLift`: they keep their coordinates.
* `Diagram.PD.DiscMutation.homflyValue_doubled_circled`: the value of the doubled code.
-/

namespace Diagram

namespace PD

open LinkPoly LinkPoly.Mutation LinkPoly.Descent

/-- A code with one component and a crossing has no component without crossings. -/
theorem loops_eq_zero_of_numComponentsB_eq_one {D : PD} (h1 : D.numComponentsB = 1)
    (c : D.Crossing) : D.loops = 0 := by
  by_contra h
  have := Fintype.card_le_one_iff.1 ((D.card_component.trans h1).le) (D.componentOf (c, 0))
    (D.loopComponent ⟨0, Nat.pos_of_ne_zero h⟩)
  exact Sum.inl_ne_inr this

/-- A cable of a code all of whose crossings are kept has no component without crossings, if the
code has none. -/
theorem loops_cable_of_loops_eq_zero (P : PD) (m : P.Component → ℕ) (hl : P.loops = 0)
    (h : ∀ c, P.InCable m c) : (P.cable m).loops = 0 := by
  refine Finset.sum_eq_zero fun i _ => if_neg fun hi => ?_
  rcases i with q | j
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    exact hi d rfl (h d.1)
  · exact absurd j.isLt (by omega)

/-- Crossings with the same over strands and numbers of copies have the same coordinates. -/
theorem cableCoordRaw_congr {P Q : PD} {m : P.Component → ℕ} {m' : Q.Component → ℕ}
    {c : P.Crossing} {c' : Q.Crossing} (t : ℕ × ℕ) (i : ZMod 4)
    (ho : ∀ i, Q.isOver (c', i) = P.isOver (c, i))
    (hm : ∀ i, Q.strandMult m' (c', i) = P.strandMult m (c, i)) :
    Q.cableCoordRaw m' ((c', t), i) = ((c', i), (P.cableCoordRaw m ((c, t), i)).2) := by
  simp only [cableCoordRaw, cablePos, cableDepth, ho, hm]

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D') (h1 : D.numComponentsB = 1) (o : D.Orientation)

/-- A dart of the code as a dart of the code with the circle. -/
abbrev numberDart (d : D.Dart) : (M.circled h1 o).code.Dart :=
  (circleNumber D (.inl d.1), d.2)

/-- The arcs of the code with the circle, at numbered crossings. -/
theorem edge_circled (x : CircleCrossing D × ZMod 4) :
    (M.circled h1 o).code.edge (circleNumber D x.1, x.2) =
      (circleNumber D (M.circleArc x).1, (M.circleArc x).2) := by
  show (circleNumber D (M.circleArc ((circleNumber D).symm (circleNumber D x.1), x.2)).1,
    (M.circleArc ((circleNumber D).symm (circleNumber D x.1), x.2)).2) = _
  rw [Equiv.symm_apply_apply]

/-- Over and under in the code with the circle, at numbered crossings. -/
theorem isOver_circled (x : CircleCrossing D × ZMod 4) :
    (M.circled h1 o).code.isOver (circleNumber D x.1, x.2) = circleOver x := by
  show circleOver ((circleNumber D).symm (circleNumber D x.1), x.2) = _
  rw [Equiv.symm_apply_apply]

/-- The directions in the code with the circle, at numbered crossings. -/
theorem out_circled (x : CircleCrossing D × ZMod 4) :
    (M.circled h1 o).ori.out (circleNumber D x.1, x.2) = M.circleOut o x := by
  show M.circleOut o ((circleNumber D).symm (circleNumber D x.1), x.2) = _
  rw [Equiv.symm_apply_apply]

/-- The crossings of the code are not marked. -/
theorem not_isMarked_numberDart (c : D.Crossing) :
    ¬ (M.circled h1 o).IsMarked (circleNumber D (.inl c)) := fun ⟨_, hk⟩ =>
  Sum.inr_ne_inl ((circleNumber D).injective hk)

/-- The region of a dart of the code. -/
theorem region_numberDart (d : D.Dart) :
    (M.circled h1 o).region (M.numberDart h1 o d) = some (M.inside d.1) := by
  rw [(M.circled h1 o).region_of_not_isMarked (M.not_isMarked_numberDart h1 o d.1)]
  show some (Sum.elim M.inside (fun _ => true) ((circleNumber D).symm (circleNumber D _))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The strands of the code are drawn twice. -/
theorem strandMult_numberDart (d : D.Dart) :
    (M.circled h1 o).code.strandMult (M.circled h1 o).doubleMult (M.numberDart h1 o d) = 2 := by
  rw [MarkedCode.strandMult_doubleMult, region_numberDart]
  rfl

/-- A crossing of the cable as a crossing of the doubled code. -/
noncomputable def doubleLift (x : (D.cable fun _ => 2).Crossing) :
    (M.circled h1 o).doubled.code.Crossing :=
  ((M.circled h1 o).code.cableCode (M.circled h1 o).doubleMult).symm
    ⟨circleNumber D (.inl (D.cableTriple (fun _ => 2) x).1),
      ⟨(D.cableTriple (fun _ => 2) x).2.1, Nat.lt_of_lt_of_eq (D.cableTriple_valid _ x).1
        (M.strandMult_numberDart h1 o ((D.cableTriple (fun _ => 2) x).1, 1)).symm⟩,
      ⟨(D.cableTriple (fun _ => 2) x).2.2, Nat.lt_of_lt_of_eq (D.cableTriple_valid _ x).2
        (M.strandMult_numberDart h1 o ((D.cableTriple (fun _ => 2) x).1, 0)).symm⟩⟩

/-- The triple of a lifted crossing. -/
theorem cableTriple_doubleLift (x : (D.cable fun _ => 2).Crossing) :
    (M.circled h1 o).code.cableTriple (M.circled h1 o).doubleMult (M.doubleLift h1 o x) =
      (circleNumber D (.inl (D.cableTriple (fun _ => 2) x).1), (D.cableTriple (fun _ => 2) x).2.1,
        (D.cableTriple (fun _ => 2) x).2.2) := by
  exact (congrArg (fun w : (c : _) × (Fin _ × Fin _) => (w.1, (w.2.1 : ℕ), (w.2.2 : ℕ)))
    (Equiv.apply_symm_apply _ _)).trans rfl

/-- **The lifted darts keep their coordinates.** -/
theorem cableCoord_doubleLift (x : (D.cable fun _ => 2).Dart) :
    (M.circled h1 o).code.cableCoord (M.circled h1 o).doubleMult (M.doubleLift h1 o x.1, x.2) =
      (M.numberDart h1 o (D.cableCoord (fun _ => 2) x).1,
        (D.cableCoord (fun _ => 2) x).2) := by
  have ho : ∀ c i, (M.circled h1 o).code.isOver (circleNumber D (.inl c), i) = D.isOver (c, i) :=
    fun c i => M.isOver_circled h1 o (.inl c, i)
  have hm : ∀ c i, (M.circled h1 o).code.strandMult (M.circled h1 o).doubleMult
      (circleNumber D (.inl c), i) = D.strandMult (fun _ => 2) (c, i) :=
    fun c i => M.strandMult_numberDart h1 o (c, i)
  refine (congrArg (fun t => (M.circled h1 o).code.cableCoordRaw (M.circled h1 o).doubleMult
    (t, x.2)) (M.cableTriple_doubleLift h1 o x.1)).trans ?_
  exact cableCoordRaw_congr ((D.cableTriple (fun _ => 2) x.1).2) x.2 (ho _) (hm _)

/-- The lifted crossings are different. -/
theorem doubleLift_injective : Function.Injective (M.doubleLift h1 o) := fun x y e => by
  have e' := congrArg
    ((M.circled h1 o).code.cableTriple (M.circled h1 o).doubleMult) e
  rw [cableTriple_doubleLift, cableTriple_doubleLift, Prod.mk.injEq, Prod.mk.injEq] at e'
  exact D.cableTriple_injective _
    (Prod.ext (Sum.inl_injective ((circleNumber D).injective e'.1)) (Prod.ext e'.2.1 e'.2.2))

/-- The lifted crossings are those that are not marked. -/
theorem exists_doubleLift_iff (y : (M.circled h1 o).doubled.code.Crossing) :
    (∃ x, M.doubleLift h1 o x = y) ↔ ¬ (M.circled h1 o).doubled.IsMarked y := by
  rw [MarkedCode.isMarked_doubled_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [cableTriple_doubleLift]
    exact M.not_isMarked_numberDart h1 o _
  · intro hy
    obtain ⟨ha, hb⟩ :=
      (M.circled h1 o).code.cableTriple_valid (M.circled h1 o).doubleMult y
    obtain ⟨c | k, hc⟩ := (circleNumber D).surjective
      ((M.circled h1 o).code.cableTriple (M.circled h1 o).doubleMult y).1
    · rw [← hc] at ha hb
      have ha' := ha.trans_eq (M.strandMult_numberDart h1 o (c, 1))
      have hb' := hb.trans_eq (M.strandMult_numberDart h1 o (c, 0))
      refine ⟨(D.cableCode fun _ => 2).symm ⟨c, ⟨_, ha'⟩, ⟨_, hb'⟩⟩,
        (M.circled h1 o).code.cableTriple_injective (M.circled h1 o).doubleMult ?_⟩
      refine (M.cableTriple_doubleLift h1 o _).trans ?_
      unfold PD.cableTriple
      rw [Equiv.apply_symm_apply]
      exact Prod.ext hc rfl
    · exact absurd ⟨k, hc⟩ hy

/-- An arc from an end leaves the circle again at the other end, on the same copy. -/
theorem edge_through_mark {d : D.Dart} {k e : ZMod 4} (he : e = 0 ∨ e = 2)
    (hin : M.circleArc (liftDart d) = (.inr k, e))
    (hout : M.circleArc (.inr k, e + 2) = liftDart (D.edge d))
    (x : (D.cable fun _ => 2).Dart) (hx : (D.cableCoord (fun _ => 2) x).1 = d)
    (hs : (D.cableCoord (fun _ => 2) x).2.2 = 0) :
    (M.circled h1 o).doubled.IsMarked
        ((M.circled h1 o).doubled.code.edge (M.doubleLift h1 o x.1, x.2)).1 ∧
      (M.circled h1 o).doubled.code.edge ((M.circled h1 o).doubled.code.opp
          ((M.circled h1 o).doubled.code.edge (M.doubleLift h1 o x.1, x.2))) =
        (M.doubleLift h1 o ((D.cable fun _ => 2).edge x).1,
          ((D.cable fun _ => 2).edge x).2) := by
  let K := M.circled h1 o
  let y : K.doubled.code.Dart := (M.doubleLift h1 o x.1, x.2)
  have hy : K.code.cableCoord K.doubleMult y =
      (M.numberDart h1 o d, (D.cableCoord (fun _ => 2) x).2) := by
    rw [← hx]
    exact M.cableCoord_doubleLift h1 o x
  have hKe : K.code.edge (M.numberDart h1 o d) = (circleNumber D (.inr k), e) := by
    refine (M.edge_circled h1 o (liftDart d)).trans ?_
    rw [hin]
  have hKo : K.code.edge (circleNumber D (.inr k), e + 2) = M.numberDart h1 o (D.edge d) := by
    refine (M.edge_circled h1 o (.inr k, e + 2)).trans ?_
    rw [hout]
    rfl
  have hmark : ∀ i, i = 0 ∨ i = 2 →
      K.code.strandMult K.doubleMult (circleNumber D (.inr k), i) = 2 ∧
        K.code.strandMult K.doubleMult (K.code.rot (circleNumber D (.inr k), i)) = 1 := by
    intro i hi
    rw [K.strandMult_doubleMult, K.strandMult_doubleMult]
    show (if K.region (K.mark k, i) = none then 1 else 2) = 2 ∧
      (if K.region (K.mark k, i + 1) = none then 1 else 2) = 1
    rw [K.region_mark, K.region_mark]
    rcases hi with rfl | rfl <;> decide
  have hover : ∀ i, i = 0 ∨ i = 2 → K.code.isOver (circleNumber D (.inr k), i) = false := by
    intro i hi
    rw [M.isOver_circled h1 o (.inr k, i)]
    rcases hi with rfl | rfl <;> rfl
  have he2 : e + 2 = 0 ∨ e + 2 = 2 := by rcases he with rfl | rfl <;> decide
  have hz := K.cableCoord_doubled_edge y (by rw [hy]; exact hs)
  rw [hy] at hz
  dsimp only at hz
  rw [hKe, hover e he] at hz
  refine ⟨(K.isMarked_doubled_iff _).2 ⟨k, (congrArg (fun w => w.1.1) hz).symm⟩, ?_⟩
  have hz2 := K.code.cableCoord_opp K.doubleMult (K.doubled.code.edge y)
  rw [hz] at hz2
  dsimp only at hz2
  rw [(hmark e he).1, (hmark e he).2] at hz2
  have hw := K.cableCoord_doubled_edge (K.doubled.code.opp (K.doubled.code.edge y))
    (by rw [hz2])
  rw [hz2] at hw
  dsimp only at hw
  rw [show K.code.opp (circleNumber D (.inr k), e) = (circleNumber D (.inr k), e + 2) from rfl,
    hKo, hover _ he2, (hmark _ he2).1] at hw
  refine K.code.cableCoord_injective K.doubleMult (hw.trans ?_)
  rw [cableCoord_doubleLift, D.cableCoord_edge_of_eq_zero _ x hs,
    D.nextInCable_eq_edge _ _ (⟨two_pos, two_pos⟩ : D.InCable (fun _ => 2) _), hx]
  have hr : (D.cableCoord (fun _ => 2) x).2.1 < 2 := (D.cableCoord_const_lt 2 x).1
  rw [show K.code.isOver (M.numberDart h1 o d) = D.isOver d from
      M.isOver_circled h1 o (liftDart d),
    show K.code.isOver (M.numberDart h1 o (D.edge d)) = D.isOver (D.edge d) from
      M.isOver_circled h1 o (liftDart (D.edge d)),
    show K.code.strandMult K.doubleMult (M.numberDart h1 o d) = 2 from
      M.strandMult_numberDart h1 o d]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = if D.isOver d = D.isOver (D.edge d) then 2 - 1 - _ else _
  dsimp only
  cases D.isOver d <;> cases D.isOver (D.edge d) <;>
    simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;> omega

/-- The two darts of a mark away from the circle lead to crossings that are not marked. -/
theorem not_isMarked_edge_doubleMark (q : ZMod 8) (i : ZMod 4) (hi : i = 0 ∨ i = 2) :
    ¬ (M.circled h1 o).doubled.IsMarked
      ((M.circled h1 o).doubled.code.edge ((M.circled h1 o).doubled.mark q, i)).1 := by
  let K := M.circled h1 o
  have hc : (K.code.cableCoord K.doubleMult (K.doubled.mark q, i)).1 =
      (K.mark (doubleGroup q), i) := by
    show ((K.code.cableTriple K.doubleMult (K.doubleMark q)).1, i) = _
    rw [K.cableTriple_doubleMark]
  have hs : (K.code.cableCoord K.doubleMult (K.doubled.mark q, i)).2.2 = 0 := by
    have h := (K.code.cableCoord_lt K.doubleMult (K.doubled.mark q, i)).2
    rw [hc, K.strandMult_doubleMult,
      show K.code.rot (K.mark (doubleGroup q), i) = (K.mark (doubleGroup q), i + 1) from rfl,
      K.region_mark] at h
    rcases hi with rfl | rfl <;> simp +decide at h <;> omega
  intro hm
  have h := (K.isMarked_doubled_iff _).1 hm
  have he := congrArg (fun w => w.1.1) (K.cableCoord_doubled_edge (K.doubled.mark q, i) hs)
  rw [hc] at he
  have h' : K.IsMarked (K.code.edge (K.mark (doubleGroup q), i)).1 := he ▸ h
  rw [show K.code.edge (K.mark (doubleGroup q), i) =
    (circleNumber D (M.circleArc (.inr (doubleGroup q), i)).1, _) from
    M.edge_circled h1 o (.inr (doubleGroup q), i)] at h'
  rcases hi with rfl | rfl
  · rw [(M.circleArc_inr _).1] at h'
    exact M.not_isMarked_numberDart h1 o _ h'
  · rw [(M.circleArc_inr _).2.2.1] at h'
    exact M.not_isMarked_numberDart h1 o _ h'

/-- Straightening the marks gives the arcs of the cable. -/
theorem straightened_doubleLift (x : (D.cable fun _ => 2).Dart) :
    (M.circled h1 o).doubled.code.straightened (M.circled h1 o).doubled.markList
        (M.doubleLift h1 o x.1, x.2) =
      (M.doubleLift h1 o ((D.cable fun _ => 2).edge x).1,
        ((D.cable fun _ => 2).edge x).2) := by
  classical
  let K := M.circled h1 o
  have hfree : ∀ w : (D.cable fun _ => 2).Crossing, ¬ K.doubled.IsMarked (M.doubleLift h1 o w) :=
    fun w => (M.exists_doubleLift_iff h1 o _).1 ⟨w, rfl⟩
  have hy := M.cableCoord_doubleLift h1 o x
  by_cases hs : (D.cableCoord (fun _ => 2) x).2.2 = 0
  · rcases M.circle_cases (liftDart (D.cableCoord (fun _ => 2) x).1) with
      ⟨k, e⟩ | ⟨k, e⟩ | ⟨d, hd, e⟩ | ⟨k, e | e | e | e⟩
    rotate_left 3
    all_goals try exact absurd (congrArg Prod.fst e) Sum.inl_ne_inr
    · have e' : (D.cableCoord (fun _ => 2) x).1 = M.innerEnd k :=
        Prod.ext (Sum.inl_injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
      obtain ⟨h2, h3⟩ := M.edge_through_mark h1 o (Or.inl rfl) (M.circleArc_innerEnd k)
        (by rw [M.edge_innerEnd]; exact (M.circleArc_inr k).2.2.1) x e' hs
      rw [K.doubled.straightened_markList (hfree x.1) fun _ => by rw [h3]; exact hfree _,
        if_pos h2, h3]
    · have e' : (D.cableCoord (fun _ => 2) x).1 = M.outerEnd k :=
        Prod.ext (Sum.inl_injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
      obtain ⟨h2, h3⟩ := M.edge_through_mark h1 o (Or.inr rfl) (M.circleArc_outerEnd k)
        (by rw [show D.edge (M.outerEnd k) = M.innerEnd k from M.cutDisc.edge_outerEnd k]
            exact (M.circleArc_inr k).1) x e' hs
      rw [K.doubled.straightened_markList (hfree x.1) fun _ => by rw [h3]; exact hfree _,
        if_pos h2, h3]
    · have e' : (D.cableCoord (fun _ => 2) x).1 = d :=
        Prod.ext (Sum.inl_injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
      have hE : K.code.edge (M.numberDart h1 o d) = M.numberDart h1 o (D.edge d) := by
        refine (M.edge_circled h1 o (liftDart d)).trans ?_
        rw [M.circleArc_of_ne hd]
        rfl
      have hz : K.doubled.code.edge (M.doubleLift h1 o x.1, x.2) =
          (M.doubleLift h1 o ((D.cable fun _ => 2).edge x).1,
            ((D.cable fun _ => 2).edge x).2) := by
        refine K.code.cableCoord_injective K.doubleMult ?_
        rw [K.cableCoord_doubled_edge _ (by rw [hy]; exact hs), hy,
          cableCoord_doubleLift, D.cableCoord_edge_of_eq_zero _ x hs,
          D.nextInCable_eq_edge _ _ (⟨two_pos, two_pos⟩ : D.InCable (fun _ => 2) _), e', hE,
          show K.code.isOver (M.numberDart h1 o d) = D.isOver d from
            M.isOver_circled h1 o (liftDart d),
          show K.code.isOver (M.numberDart h1 o (D.edge d)) = D.isOver (D.edge d) from
            M.isOver_circled h1 o (liftDart (D.edge d)),
          show K.code.strandMult K.doubleMult (M.numberDart h1 o d) =
            D.strandMult (fun _ => 2) d from M.strandMult_numberDart h1 o d]
      have hn : ¬ K.doubled.IsMarked (K.doubled.code.edge (M.doubleLift h1 o x.1, x.2)).1 := by
        rw [hz]
        exact hfree _
      rw [K.doubled.straightened_markList (hfree x.1) fun h => absurd h hn, if_neg hn, hz]
  · have hz : K.doubled.code.edge (M.doubleLift h1 o x.1, x.2) =
        (M.doubleLift h1 o ((D.cable fun _ => 2).edge x).1,
          ((D.cable fun _ => 2).edge x).2) := by
      refine K.code.cableCoord_injective K.doubleMult ?_
      rw [K.code.cableCoord_edge_of_ne_zero _ _ (by rw [hy]; exact hs), hy,
        cableCoord_doubleLift, D.cableCoord_edge_of_ne_zero _ x hs, K.code.strandMult_smooth,
        D.strandMult_smooth,
        show K.code.strandMult K.doubleMult (M.numberDart h1 o _) =
          D.strandMult (fun _ => 2) (D.cableCoord (fun _ => 2) x).1 from
          M.strandMult_numberDart h1 o _,
        show K.code.strandMult K.doubleMult
          (K.code.rot (M.numberDart h1 o (D.cableCoord (fun _ => 2) x).1)) =
          D.strandMult (fun _ => 2) (D.rot (D.cableCoord (fun _ => 2) x).1) from
          M.strandMult_numberDart h1 o (D.rot (D.cableCoord (fun _ => 2) x).1)]
      rfl
    have hn : ¬ K.doubled.IsMarked (K.doubled.code.edge (M.doubleLift h1 o x.1, x.2)).1 := by
      rw [hz]
      exact hfree _
    rw [K.doubled.straightened_markList (hfree x.1) fun h => absurd h hn, if_neg hn, hz]

/-- The doubled code has no component without crossings. -/
theorem loops_doubled_circled : (M.circled h1 o).doubled.code.loops = 0 :=
  loops_cable_of_loops_eq_zero _ _
    (loops_eq_zero_of_numComponentsB_eq_one (D := D) h1 (M.innerEnd 0).1 :
      (M.circled h1 o).code.loops = 0)
    (M.circled h1 o).inCable_doubleMult

/-- The doubled code erases to the cable with a component without crossings. -/
theorem erasesCarrying_doubled_circled {oE : (D.cable fun _ => 2).addLoop.Orientation}
    (hoE : ∀ x, oE.out x = o.out ((D.cableTriple (fun _ => 2) x.1).1, x.2)) :
    (M.circled h1 o).doubled.code.ErasesCarrying (M.circled h1 o).doubled.markList
      (D.cable fun _ => 2).addLoop (M.circled h1 o).doubled.ori.out oE.out := by
  refine ⟨M.doubleLift h1 o, fun _ => 0, ⟨?_, M.doubleLift_injective h1 o, fun b => ?_,
    fun x i => ?_, fun x i => ?_⟩, fun x i => ?_⟩
  · rw [(M.circled h1 o).doubled.closedStrands_markList
      (M.not_isMarked_edge_doubleMark h1 o), M.loops_doubled_circled h1 o]
    show (D.cable fun _ => 2).loops + 1 = 0 + 1
    rw [D.loops_cable_const, loops_eq_zero_of_numComponentsB_eq_one h1 (M.innerEnd 0).1,
      Nat.mul_zero]
  · rw [MarkedCode.mem_markList, ← not_iff_not, ← M.exists_doubleLift_iff h1 o b]
    simp
    rfl
  · rw [add_zero, add_zero]
    exact M.straightened_doubleLift h1 o (x, i)
  · rw [add_zero]
    exact (congrArg (fun t => (M.circled h1 o).code.isOver (t.1, i))
      (M.cableTriple_doubleLift h1 o x)).trans (M.isOver_circled h1 o (.inl _, i))
  · rw [add_zero]
    rw [hoE]
    exact (congrArg (fun t => (M.circled h1 o).ori.out (t.1, i))
      (M.cableTriple_doubleLift h1 o x)).trans (M.out_circled h1 o (.inl _, i))

/-- **The value of the doubled code with the circle**: `δ` times that of the cable. -/
theorem homflyValue_doubled_circled {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}
    (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (oE : (D.cable fun _ => 2).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((D.cableTriple (fun _ => 2) x.1).1, x.2)) :
    homflyValue a z δ (M.circled h1 o).doubled.diagram =
      δ * homflyValue a z δ ⟨D.cable fun _ => 2, oE⟩ := by
  obtain ⟨oL, hoL⟩ : ∃ oL : (D.cable fun _ => 2).addLoop.Orientation, oL.out = oE.out :=
    ⟨⟨oE.out, oE.out_edge, oE.out_opp, fun _ => true⟩, rfl⟩
  rw [← MarkedCode.homflyValue_eq_of_erases hδ (M.circled h1 o).doubled
      ⟨(D.cable fun _ => 2).addLoop, oL⟩
      (M.erasesCarrying_doubled_circled h1 o fun x => (congrFun hoL x).trans (hoE x)),
    homflyValue_addLoop hδ ⟨D.cable fun _ => 2, oE⟩ oL hoL]
  refine Or.inl ?_
  show 0 < (D.cable fun _ => 2).numCrossings
  rw [D.numCrossings_cable_const]
  exact Nat.mul_pos (by norm_num) (M.innerEnd 0).1.pos

end DiscMutation

end PD

end Diagram
