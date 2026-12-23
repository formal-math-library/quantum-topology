/-
Layouts: the darts of an oriented code and the order of the sides of the Seifert circles.
-/
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Knot.SeifertAlgorithm.Layout

/-!
# Layouts: the combinatorics of an oriented code

The Seifert resolution joins the dart along which the over strand arrives at a crossing to the
dart along which the under strand leaves, and the dart along which the under strand arrives to the
dart along which the over strand leaves.  Hence the permutation
`Knot.SeifertAlgorithm.sidePerm` of the sides preserves the sides of the outgoing darts, and its
cycles through them are the Seifert circles.
-/

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation}

/-- The direction of a strand at the dart `2` of a crossing is opposite to that at the dart
`0`. -/
theorem out_two (o : P.Orientation) (c : P.Crossing) : o.out (c, 2) = !o.out (c, 0) :=
  o.out_opp (c, 0)

/-- The direction of a strand at the dart `3` of a crossing is opposite to that at the dart
`1`. -/
theorem out_three (o : P.Orientation) (c : P.Crossing) : o.out (c, 3) = !o.out (c, 1) :=
  o.out_opp (c, 1)

/-- The Seifert resolution at a crossing, from the directions of the strands at the darts `0` and
`1` and from the dart of the over strand. -/
theorem seifertResolution_eq (o : P.Orientation) (c : P.Crossing) :
    P.seifertResolution o c = !((o.out (c, 0) == o.out (c, 1)) != P.oddOver c) := by
  unfold PD.seifertResolution PD.sign
  cases (o.out (c, 0) == o.out (c, 1)) != P.oddOver c <;> rfl

/-- The over strand leaves a crossing along `overOut`. -/
theorem out_overOut (o : P.Orientation) (c : P.Crossing) : o.out (overOut o c) = true := by
  have h2 := out_two o c
  have h3 := out_three o c
  unfold overOut
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    simp_all

/-- The under strand leaves a crossing along `underOut`. -/
theorem out_underOut (o : P.Orientation) (c : P.Crossing) : o.out (underOut o c) = true := by
  have h2 := out_two o c
  have h3 := out_three o c
  unfold underOut
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    simp_all

/-- The dart `overOut o c` is a dart of the crossing `c`. -/
theorem overOut_fst (o : P.Orientation) (c : P.Crossing) : (overOut o c).1 = c := by
  unfold overOut
  split_ifs <;> rfl

/-- The dart `underOut o c` is a dart of the crossing `c`. -/
theorem underOut_fst (o : P.Orientation) (c : P.Crossing) : (underOut o c).1 = c := by
  unfold underOut
  split_ifs <;> rfl

/-- The dart `overOut o c` lies on the over strand. -/
theorem isOver_overOut (o : P.Orientation) (c : P.Crossing) :
    P.isOver (overOut o c) = true := by
  unfold overOut
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    simp (config := { decide := true }) [P.isOver_eq, hodd]

/-- The dart `underOut o c` lies on the under strand. -/
theorem isOver_underOut (o : P.Orientation) (c : P.Crossing) :
    P.isOver (underOut o c) = false := by
  unfold underOut
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    simp (config := { decide := true }) [P.isOver_eq, hodd]

/-- An outgoing dart of the over strand is `overOut` of its crossing. -/
theorem eq_overOut {d : P.Dart} (ho : o.out d = true) (hd : P.isOver d = true) :
    d = overOut o d.1 := by
  obtain ⟨c, i⟩ := d
  have h2 := out_two o c
  have h3 := out_three o c
  rw [P.isOver_eq] at hd
  unfold overOut
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    rcases PD.zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp_all (config := { decide := true })

/-- An outgoing dart of the under strand is `underOut` of its crossing. -/
theorem eq_underOut {d : P.Dart} (ho : o.out d = true) (hd : P.isOver d = false) :
    d = underOut o d.1 := by
  obtain ⟨c, i⟩ := d
  have h2 := out_two o c
  have h3 := out_three o c
  rw [P.isOver_eq] at hd
  unfold underOut
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    rcases PD.zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp_all (config := { decide := true })

/-- An incoming dart of the over strand is opposite to `overOut` of its crossing. -/
theorem eq_opp_overOut {d : P.Dart} (ho : o.out d = false) (hd : P.isOver d = true) :
    d = P.opp (overOut o d.1) := by
  obtain ⟨c, i⟩ := d
  have h2 := out_two o c
  have h3 := out_three o c
  rw [P.isOver_eq] at hd
  unfold overOut PD.opp
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    rcases PD.zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp_all (config := { decide := true })

/-- An incoming dart of the under strand is opposite to `underOut` of its crossing. -/
theorem eq_opp_underOut {d : P.Dart} (ho : o.out d = false) (hd : P.isOver d = false) :
    d = P.opp (underOut o d.1) := by
  obtain ⟨c, i⟩ := d
  have h2 := out_two o c
  have h3 := out_three o c
  rw [P.isOver_eq] at hd
  unfold underOut PD.opp
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    rcases PD.zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp_all (config := { decide := true })

/-- The Seifert resolution joins the incoming dart of the over strand to the outgoing dart of the
under strand. -/
theorem smooth_of_isOver {d : P.Dart} (ho : o.out d = false) (hd : P.isOver d = true) :
    P.smooth (P.seifertResolution o) d = underOut o d.1 := by
  obtain ⟨c, i⟩ := d
  have h2 := out_two o c
  have h3 := out_three o c
  have hs := seifertResolution_eq o c
  unfold PD.smooth underOut
  rw [P.isOver_eq] at hd ⊢
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    rcases PD.zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp_all (config := { decide := true })

/-- The Seifert resolution joins the incoming dart of the under strand to the outgoing dart of the
over strand. -/
theorem smooth_of_not_isOver {d : P.Dart} (ho : o.out d = false) (hd : P.isOver d = false) :
    P.smooth (P.seifertResolution o) d = overOut o d.1 := by
  obtain ⟨c, i⟩ := d
  have h2 := out_two o c
  have h3 := out_three o c
  have hs := seifertResolution_eq o c
  unfold PD.smooth overOut
  rw [P.isOver_eq] at hd ⊢
  cases hodd : P.oddOver c <;> cases ha : o.out (c, 0) <;> cases hb : o.out (c, 1) <;>
    rcases PD.zmod_four_cases i with rfl | rfl | rfl | rfl <;>
    simp_all (config := { decide := true })

/-- The Seifert resolution joins an incoming dart to an outgoing dart and an outgoing dart to an
incoming dart. -/
theorem out_smooth (d : P.Dart) : o.out (P.smooth (P.seifertResolution o) d) = !o.out d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (f : ZMod 4 → Bool) (w : Bool), (∀ j, f (j + 2) = !f j) →
      ∀ j, f (if (decide (j = 1 ∨ j = 3) == w) = !((f 0 == f 1) != w) then j + 1 else j - 1) =
        !f j := by
    decide
  have h := key (fun j => o.out (c, j)) (P.oddOver c) (fun j => o.out_opp (c, j)) i
  rw [← h, PD.smooth, P.isOver_eq c i, seifertResolution_eq o c]
  split_ifs <;> rfl

/-- The outgoing end of an arc is an outgoing dart. -/
theorem out_outEnd (o : P.Orientation) (d : P.Dart) : o.out (outEnd o d) = true := by
  unfold outEnd
  split_ifs with h
  · exact h
  · rw [o.out_edge, Bool.eq_false_iff.2 h]
    rfl

/-- The side after a free arc is the arc of the smoothing in the next window. -/
theorem sidePerm_apply_false (d : P.Dart) : sidePerm o (d, false) = (d, true) := rfl

/-- The side after an arc of a smoothing is the free arc of the dart at its end. -/
theorem sidePerm_apply_true (d : P.Dart) :
    sidePerm o (d, true) = (P.smooth (P.seifertResolution o) (P.edge d), false) := rfl

/-- The order of the sides preserves the sides of the outgoing darts. -/
theorem out_sidePerm {x : P.Dart × Bool} (hx : o.out x.1 = true) :
    o.out (sidePerm o x).1 = true := by
  obtain ⟨d, b⟩ := x
  cases b
  · exact hx
  · have he : o.out (P.edge d) = false := by
      rw [o.out_edge, show o.out d = true from hx]
      rfl
    rw [sidePerm_apply_true]
    cases hov : P.isOver (P.edge d)
    · rw [smooth_of_not_isOver he hov]
      exact out_overOut o _
    · rw [smooth_of_isOver he hov]
      exact out_underOut o _

/-- The cycle of a free arc has at least two sides. -/
theorem two_le_minimalPeriod_sidePerm (o : P.Orientation) (d : P.Dart) :
    2 ≤ Function.minimalPeriod (sidePerm o) (d, false) := by
  have hper : ((d, false) : P.Dart × Bool) ∈ Function.periodicPts (sidePerm o) := by
    refine Function.mk_mem_periodicPts (orderOf_pos (sidePerm o)) ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one,
      Equiv.Perm.one_apply]
  have := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hne : Function.minimalPeriod (sidePerm o) (d, false) ≠ 1 := by
    intro h
    have h1 : sidePerm o (d, false) = (d, false) := Function.minimalPeriod_eq_one_iff_isFixedPt.1 h
    rw [sidePerm_apply_false] at h1
    exact Bool.noConfusion (congrArg Prod.snd h1)
  omega

/-- The two ends of an arc have the same first dart on their circle. -/
theorem circleRoot_edge (s : P.State) (d : P.Dart) :
    P.circleRoot s (P.edge d) = P.circleRoot s d :=
  congrArg Subtype.val (Sum.inl.inj (P.dartCircle_edge s d))

/-- Two ends joined by the smoothing of a crossing have the same first dart on their circle. -/
theorem circleRoot_smooth (s : P.State) (d : P.Dart) :
    P.circleRoot s (P.smooth s d) = P.circleRoot s d :=
  congrArg Subtype.val (Sum.inl.inj (P.dartCircle_smooth s d))

/-- Two steps of the order of the sides, from a free arc: along the arc to the next window and
along the arc of the smoothing there. -/
theorem sidePerm_pow_two_mul (k : ℕ) (d : P.Dart) :
    (sidePerm o ^ (2 * k)) (d, false) =
      (((P.smoothPerm (P.seifertResolution o) * P.edgePerm) ^ k) d, false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      pow_succ', Equiv.Perm.mul_apply]
    rfl

/-- **The cycles of the sides are the Seifert circles.**  The sides reached from the free arc of
the outgoing end of the arc of a dart `r` which is the first dart on its circle are the sides of
the outgoing darts on the circle of `r`. -/
theorem exists_pow_sidePerm_eq_iff {r : P.Dart}
    (hr : P.IsFirstOnCircle (P.seifertResolution o) r) (x : P.Dart × Bool) :
    (∃ k : ℕ, (sidePerm o ^ k) (outEnd o r, false) = x) ↔
      o.out x.1 = true ∧ P.circleRoot (P.seifertResolution o) x.1 = r := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero =>
      refine ⟨out_outEnd o r, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply, outEnd]
      split_ifs
      · exact (P.circleRoot_eq_self_iff _ r).2 hr
      · rw [circleRoot_edge]
        exact (P.circleRoot_eq_self_iff _ r).2 hr
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      generalize (sidePerm o ^ k) (outEnd o r, false) = y at ih ⊢
      obtain ⟨d, b⟩ := y
      cases b
      · exact ih
      · rw [sidePerm_apply_true]
        refine ⟨?_, ?_⟩
        · rw [out_smooth, o.out_edge, ih.1]
          rfl
        · rw [circleRoot_smooth, circleRoot_edge]
          exact ih.2
  · obtain ⟨d, b⟩ := x
    rintro ⟨hd, hroot⟩
    have hrel : InvolutionPair.CircleRel P.edgePerm (P.smoothPerm (P.seifertResolution o)) r d := by
      have h := P.circleRel_circleRoot (P.seifertResolution o) d
      rw [hroot] at h
      exact InvolutionPair.circleRel_symm (e := P.edgePerm)
        (a := P.smoothPerm (P.seifertResolution o))
        P.edge_edge (P.smooth_involutive _) h
    have hcyc : (P.smoothPerm (P.seifertResolution o) * P.edgePerm).SameCycle (outEnd o r)
        (if o.out d = true then d else P.edgePerm d) :=
      (InvolutionPair.circleRel_iff_sameCycle (e := P.edgePerm)
        (a := P.smoothPerm (P.seifertResolution o)) (χ := o.out) P.edge_edge
        (P.smooth_involutive (P.seifertResolution o)) o.out_edge (out_smooth) true r d).1 hrel
    rw [if_pos hd] at hcyc
    obtain ⟨n, hn⟩ := hcyc.exists_nat_pow_eq
    have h2 : (sidePerm o ^ (2 * n)) (outEnd o r, false) = (d, false) := by
      rw [sidePerm_pow_two_mul, hn]
    cases b
    · exact ⟨2 * n, h2⟩
    · refine ⟨2 * n + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, h2]
      rfl

end Knot.SeifertAlgorithm
