/-
The curves of a code in its glued squares.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Big
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Lines

/-!
# The curves of a code

The ends of one curve make a set of darts closed under passing along an arc and under going
straight at a crossing, with no two neighbours at a crossing.  The half of the arc at an end is
the segment `[0, 2]` of the real axis in the big square of that end, and the curve is the straight
line of these halves, an embedded circle.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.IsCurveClass`: the ends of one curve.
* `FloerTheory.BorderedUniqueness.Realise.arcSet`: the half of an arc at an end.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.IsCurveClass.range_circle`: the curve of a class.
* `FloerTheory.BorderedUniqueness.Realise.IsCurveClass.transverse`: two curves cross transversely.
* `FloerTheory.BorderedUniqueness.Realise.bigPt_real_eq`: halves of arcs meet only at their ends.
-/

noncomputable section

open Set Complex Equiv Function HeegaardFloer

namespace FloerTheory.BorderedUniqueness.Realise

variable {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- The end met going straight on at the other end of an arc. -/
def nextDart (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  ((edge d).1, (edge d).2 + 2)

/-- The ends of one curve. -/
structure IsCurveClass (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (D : Set (Fin m × ZMod 4)) :
    Prop where
  /-- Arcs stay on the curve. -/
  edge_mem : ∀ d ∈ D, edge d ∈ D
  /-- Opposite ends are on one curve. -/
  add_two : ∀ d ∈ D, (d.1, d.2 + 2) ∈ D
  /-- Neighbouring ends are not. -/
  succ_notMem : ∀ d ∈ D, (d.1, d.2 + 1) ∉ D
  /-- Going straight reaches each crossing of the curve. -/
  exists_next : ∀ d ∈ D, ∀ e ∈ D, ∃ k : ℕ, ((nextDart edge)^[k] d).1 = e.1

variable (he : Involutive edge) (σ : Perm (Fin m × ZMod 4))

/-- The glued squares of the code. -/
abbrev codeSquares : SquareGluing (Sub m) :=
  squares (facePerm edge he) σ

/-- The half of the arc at an end. -/
def arcSet (d : Fin m × ZMod 4) : Set (codeSquares he σ).Space :=
  (fun x : ℝ => bigPt (facePerm edge he) σ d x) '' Icc 0 2

variable {he σ}

theorem facePerm_symm_sub_one (d : Fin m × ZMod 4) :
    (facePerm edge he).symm (d.1, d.2 - 1) = edge d := by
  rw [facePerm_symm_apply, sub_add_cancel]

/-- At a crossing four corners meet. -/
theorem order_crossing (d : Fin m × ZMod 4) : (codeSquares he σ).order ((d, 0), 0) = 4 := by
  refine order_eq_four ?_ ?_ <;> simp only [rot_zero, sideMap_symm_zero]
  · simp only [add_assoc]
    rw [show (1 : ZMod 4) + (1 + (1 + 1)) = 0 from rfl, add_zero]
  · intro h
    have h2 := congrArg (fun x : Sub m × ZMod 4 => x.1.1.2) h
    simp [add_assoc] at h2
    exact absurd h2 (by decide)

/-- At the middle of an arc four corners meet. -/
theorem order_edgeMiddle (hne : ∀ d, edge d ≠ d) (d : Fin m × ZMod 4) :
    (codeSquares he σ).order ((d, 3), 0) = 4 := by
  have e : (d.1, d.2 + 1) ≠ edge (d.1, d.2 + 1) := (hne _).symm
  refine order_eq_four ?_ ?_ <;>
    simp only [rot_zero, sideMap_symm_three, sideMap_symm_one, facePerm_symm_apply,
      sub_add_cancel, Prod.mk.eta]
  · rw [he]
    simp
  · intro h
    have h2 := congrArg (fun x : Sub m × ZMod 4 => x.1.1) h
    simp only [Prod.ext_iff] at h2
    exact e (Prod.ext h2.1.symm (sub_eq_iff_eq_add.1 h2.2).symm)

/-- At the middle of a half of an arc four corners meet. -/
theorem order_halfMiddle (d : Fin m × ZMod 4) :
    (codeSquares he σ).order ((d, 1), 3) = 4 ∧ (codeSquares he σ).order ((d, 0), 3) = 4 := by
  constructor <;> refine order_eq_four ?_ ?_ <;>
    simp +decide [rot_three, rot_one, sideMap_zero, sideMap_three,
      show (-1 : ZMod 4) = 3 from rfl, Prod.ext_iff]

/-- A half of an arc continues to its middle. -/
theorem straight_start (d : Fin m × ZMod 4) :
    (codeSquares he σ).straight ((d, 0), 0) = ((d, 1), 3) := by
  rw [SquareGluing.straight_apply, pair_zero, sideMap_zero, rot_three, rot_one,
    show (0 : ZMod 4) - 1 = 3 from rfl, sideMap_three, sub_add_cancel]

theorem straight_middle (d : Fin m × ZMod 4) :
    (codeSquares he σ).straight ((d, 1), 3) = (((((edge d).1, (edge d).2 - 1)), 3), 0) := by
  rw [SquareGluing.straight_apply, pair_three, sideMap_symm_one, rot_zero, sideMap_symm_three,
    rot_zero, sideMap_symm_one, facePerm_symm_sub_one]

theorem straight_back (d : Fin m × ZMod 4) :
    (codeSquares he σ).straight ((d, 3), 0) = ((d, 0), 3) := by
  rw [SquareGluing.straight_apply, pair_zero, sideMap_three, rot_three, rot_one,
    show (1 : ZMod 4) - 1 = 0 from rfl, sideMap_zero, add_sub_cancel_right]

theorem straight_end (d : Fin m × ZMod 4) :
    (codeSquares he σ).straight ((d, 0), 3) = (((d.1, d.2 + 3), 0), 0) := by
  rw [SquareGluing.straight_apply, pair_three, sideMap_symm_zero, rot_zero, sideMap_symm_zero,
    rot_zero, sideMap_symm_zero]
  simp only [add_assoc]
  rw [show (1 : ZMod 4) + (1 + 1) = 3 from rfl]

/-- Four steps along the curve reach the next end. -/
theorem straight_four (d : Fin m × ZMod 4) :
    (codeSquares he σ).straight ((codeSquares he σ).straight ((codeSquares he σ).straight
      ((codeSquares he σ).straight ((d, 0), 0)))) = ((nextDart edge d, 0), 0) := by
  rw [straight_start, straight_middle, straight_back, straight_end, nextDart, sub_add,
    show (1 : ZMod 4) - 3 = -2 from rfl, sub_neg_eq_add]

/-- The sides along the curve. -/
def IsCurveSide (D : Set (Fin m × ZMod 4)) (s : Sub m × ZMod 4) : Prop :=
  ∃ d ∈ D, s = ((d, 0), 0) ∨ s = ((d, 1), 3) ∨ s = (((d.1, d.2 - 1), 3), 0) ∨
    s = (((d.1, d.2 - 1), 0), 3)

theorem side_subset_arcSet (d : Fin m × ZMod 4) (t : Icc (0 : ℝ) 1) :
    (codeSquares he σ).pt ((codeSquares he σ).side ((d, 0), 0) t) ∈ arcSet he σ d ∧
      (codeSquares he σ).pt ((codeSquares he σ).side ((d, 1), 3) t) ∈ arcSet he σ d ∧
      (codeSquares he σ).pt ((codeSquares he σ).side (((d.1, d.2 - 1), 3), 0) t) ∈ arcSet he σ d ∧
      (codeSquares he σ).pt ((codeSquares he σ).side (((d.1, d.2 - 1), 0), 3) t) ∈
        arcSet he σ d := by
  have h : ∀ t : Icc (0 : ℝ) 1,
      (codeSquares he σ).pt ((codeSquares he σ).side ((d, 0), 0) t) ∈ arcSet he σ d ∧
      (codeSquares he σ).pt ((codeSquares he σ).side ((d, 1), 3) t) ∈ arcSet he σ d := fun t => by
    constructor
    · refine ⟨t, ⟨t.2.1, by linarith [t.2.2]⟩, ?_⟩
      show bigPt _ _ d _ = _
      rw [show ((t : ℝ) : ℂ) = toBig 0 (sidePoint 0 t) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero] <;> ring,
        bigPt_toBig _ 0 (sidePoint_mem 0 t.2)]
      rfl
    · refine ⟨1 + t, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩
      show bigPt _ _ d _ = _
      rw [show ((1 + t : ℝ) : ℂ) = toBig 1 (sidePoint 3 t) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_one, turn_three] <;> ring,
        bigPt_toBig _ 1 (sidePoint_mem 3 t.2)]
      rfl
  refine ⟨(h t).1, (h t).2, ?_, ?_⟩
  · have e := (codeSquares he σ).pt_side_pair (((d.1, d.2 - 1), 3), 0) t
    rw [pair_zero, sideMap_three] at e
    simp only [sub_add_cancel, Prod.mk.eta] at e
    exact e ▸ (h _).2
  · have e := (codeSquares he σ).pt_side_pair (((d.1, d.2 - 1), 0), 3) t
    rw [pair_three, sideMap_symm_zero] at e
    simp only [sub_add_cancel, Prod.mk.eta] at e
    exact e ▸ (h _).1

variable {D : Set (Fin m × ZMod 4)}

theorem IsCurveClass.isCurveSide_zpow (hD : IsCurveClass edge D) {d : Fin m × ZMod 4}
    (hd : d ∈ D) (n : ℤ) :
    IsCurveSide D (((codeSquares he σ).straight ^ n) ((d, 0), 0)) := by
  have hstep : ∀ s, IsCurveSide D s → IsCurveSide D ((codeSquares he σ).straight s) := by
    rintro s ⟨d, hd, rfl | rfl | rfl | rfl⟩
    · exact ⟨d, hd, Or.inr (Or.inl (straight_start d))⟩
    · exact ⟨_, hD.edge_mem d hd, Or.inr (Or.inr (Or.inl (straight_middle d)))⟩
    · exact ⟨d, hd, Or.inr (Or.inr (Or.inr (straight_back _)))⟩
    · refine ⟨_, hD.add_two d hd, Or.inl ((straight_end _).trans ?_)⟩
      rw [sub_add, show (1 : ZMod 4) - 3 = -2 from rfl, sub_neg_eq_add]
  obtain ⟨i, hi⟩ := (show (codeSquares he σ).straight.SameCycle ((d, 0), 0)
    (((codeSquares he σ).straight ^ n) ((d, 0), 0)) from ⟨n, rfl⟩).exists_nat_pow_eq
  rw [← hi]
  clear hi
  induction i with
  | zero => exact ⟨d, hd, Or.inl rfl⟩
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    exact hstep _ ih

/-- The curve is a straight line. -/
theorem IsCurveClass.isStraightLine (hD : IsCurveClass edge D) (hne : ∀ d, edge d ≠ d)
    {d : Fin m × ZMod 4} (hd : d ∈ D) : (codeSquares he σ).IsStraightLine ((d, 0), 0) where
  order_eq n := by
    obtain ⟨e, -, h | h | h | h⟩ := hD.isCurveSide_zpow (he := he) (σ := σ) hd n <;> rw [h]
    · exact order_crossing e
    · exact (order_halfMiddle e).1
    · exact order_edgeMiddle hne _
    · exact (order_halfMiddle _).2
  rot_ne n n' := by
    obtain ⟨e, he', h | h | h | h⟩ := hD.isCurveSide_zpow (he := he) (σ := σ) hd n <;>
      obtain ⟨e', he'', h' | h' | h' | h'⟩ := hD.isCurveSide_zpow (he := he) (σ := σ) hd n' <;>
      rw [h, h'] <;> intro hh <;>
      simp +decide [rot_zero, rot_three, sideMap_symm_zero, sideMap_symm_three,
        Prod.ext_iff] at hh <;>
      exact absurd he'' ((Prod.ext hh.1 hh.2 : e' = (e.1, e.2 + 1)) ▸ hD.succ_notMem e he')

/-- Along the curve every end of the class or its opposite starts a side. -/
theorem IsCurveClass.exists_zpow (hD : IsCurveClass edge D) (he : Involutive edge) {d e : Fin m × ZMod 4} (hd : d ∈ D)
    (he' : e ∈ D) :
    ∃ x, (x = e ∨ x = (e.1, e.2 + 2)) ∧ ∃ k : ℕ, (k ≠ 0) ∧ (nextDart edge)^[k] d = x := by
  obtain ⟨k, hk⟩ := hD.exists_next d hd e he'
  have hinj : Injective (nextDart edge) := fun a b h => by
    simp only [nextDart, Prod.ext_iff, add_left_inj] at h
    exact he.injective (Prod.ext h.1 h.2)
  have hpos := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts d)
  set x := (nextDart edge)^[k + minimalPeriod (nextDart edge) d] d
  have hx : x = (nextDart edge)^[k] d := by
    simp only [x, iterate_add_apply, iterate_minimalPeriod]
  have hxD : x ∈ D := by
    rw [hx]
    clear hk hx
    induction k with
    | zero => exact hd
    | succ k ih =>
      rw [iterate_succ_apply']
      exact hD.add_two _ (hD.edge_mem _ ih)
  rw [← hx] at hk
  refine ⟨x, ?_, _, by omega, rfl⟩
  rcases zmod_four_cases (x.2 - e.2) with h | h | h | h <;> rw [sub_eq_iff_eq_add'] at h
  · exact Or.inl (Prod.ext hk (by simpa using h))
  · exact absurd (show (e.1, e.2 + 1) ∈ D from h ▸ hk ▸ hxD) (hD.succ_notMem e he')
  · exact Or.inr (Prod.ext hk h)
  · refine absurd (show (e.1, e.2 + 2 + 1) ∈ D from ?_) (hD.succ_notMem _ (hD.add_two e he'))
    rw [show e.2 + 2 + 1 = e.2 + 3 by rw [add_assoc]; rfl]
    exact h ▸ hk ▸ hxD

theorem straight_iterate (d : Fin m × ZMod 4) (k : ℕ) :
    ((codeSquares he σ).straight ^ ((4 * k : ℕ) : ℤ)) ((d, 0), 0) =
      (((nextDart edge)^[k] d, 0), 0) := by
  rw [zpow_natCast]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by ring, pow_succ', Perm.mul_apply, pow_succ',
      Perm.mul_apply, pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih, straight_four,
      iterate_succ_apply']

/-- Crossings of the curve are met at whole times. -/
theorem IsCurveClass.exists_time (hD : IsCurveClass edge D) {d e : Fin m × ZMod 4} (hd : d ∈ D)
    (he' : e ∈ D) : ∃ n : ℤ, ((codeSquares he σ).straight ^ n) ((d, 0), 0) = ((e, 0), 0) ∨
      ((codeSquares he σ).straight ^ n) ((d, 0), 0) = (((e.1, e.2 + 2), 0), 0) := by
  obtain ⟨x, hx, k, -, hk⟩ := hD.exists_zpow he hd he'
  refine ⟨((4 * k : ℕ) : ℤ), ?_⟩
  rw [straight_iterate, hk]
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The curve is the union of its halves of arcs.** -/
theorem IsCurveClass.range_circle (hD : IsCurveClass edge D) {d : Fin m × ZMod 4} (hd : d ∈ D) :
    range ((codeSquares he σ).circle ((d, 0), 0)) = ⋃ e ∈ D, arcSet he σ e := by
  rw [SquareGluing.range_circle]
  refine subset_antisymm ?_ (iUnion₂_subset fun e he' => ?_)
  · intro x hx
    obtain ⟨n, t, rfl⟩ := (codeSquares he σ).mem_range_line.1 hx
    obtain ⟨e, he', h⟩ := hD.isCurveSide_zpow (he := he) (σ := σ) hd n
    have hs := side_subset_arcSet (he := he) (σ := σ) e t
    refine mem_iUnion₂.2 ⟨e, he', ?_⟩
    rcases h with h | h | h | h <;> rw [h]
    exacts [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  · -- both halves of the sides at `e` are on the line
    set S := codeSquares he σ
    obtain ⟨x, hx, k, hk0, hk⟩ := hD.exists_zpow he hd he'
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ((S.straight ^ n) ((d, 0), 0) = ((e, 0), 0) ∧
          (S.straight ^ (n + 1)) ((d, 0), 0) = ((e, 1), 3)) ∨
        ((S.straight ^ (n + 1)) ((d, 0), 0) = (((e.1, e.2 - 1), 0), 3) ∧
          (S.straight ^ n) ((d, 0), 0) = (((e.1, e.2 - 1), 3), 0)) := by
      rcases hx with rfl | rfl
      · refine ⟨((4 * k : ℕ) : ℤ), Or.inl ⟨by rw [straight_iterate, hk], ?_⟩⟩
        rw [S.straight_zpow_succ, straight_iterate, hk, straight_start]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [iterate_succ_apply', nextDart, Prod.ext_iff] at hk
        have hb : edge ((nextDart edge)^[k] d) = e :=
          Prod.ext hk.1 (add_right_cancel hk.2)
        have h2 : (S.straight ^ (((4 * k : ℕ) : ℤ) + 1 + 1)) ((d, 0), 0) =
            (((e.1, e.2 - 1), 3), 0) := by
          rw [S.straight_zpow_succ, S.straight_zpow_succ, straight_iterate, straight_start,
            straight_middle, hb]
        refine ⟨((4 * k : ℕ) : ℤ) + 1 + 1, Or.inr ⟨?_, h2⟩⟩
        rw [S.straight_zpow_succ, h2, straight_back]
    have hmem : ∀ (a : ℤ) t, S.pt (S.side ((S.straight ^ a) ((d, 0), 0)) t) ∈
        range (S.line ((d, 0), 0)) := fun a t => S.mem_range_line.2 ⟨a, t, rfl⟩
    have h0 : ∀ t, S.pt (S.side ((e, 0), 0) t) ∈ range (S.line ((d, 0), 0)) := fun t => by
      rcases hn with ⟨h, -⟩ | ⟨h, -⟩
      · exact h ▸ hmem n t
      · have e1 := S.pt_side_pair (((e.1, e.2 - 1), 0), 3) (SquareGluing.flipTime t)
        rw [pair_three, sideMap_symm_zero] at e1
        simp only [sub_add_cancel, Prod.mk.eta, SquareGluing.flipTime_flipTime] at e1
        exact e1 ▸ h ▸ hmem (n + 1) _
    have h1 : ∀ t, S.pt (S.side ((e, 1), 3) t) ∈ range (S.line ((d, 0), 0)) := fun t => by
      rcases hn with ⟨-, h⟩ | ⟨-, h⟩
      · exact h ▸ hmem (n + 1) t
      · have e1 := S.pt_side_pair (((e.1, e.2 - 1), 3), 0) (SquareGluing.flipTime t)
        rw [pair_zero, sideMap_three] at e1
        simp only [sub_add_cancel, Prod.mk.eta, SquareGluing.flipTime_flipTime] at e1
        exact e1 ▸ h ▸ hmem n _
    rintro _ ⟨v, hv, rfl⟩
    show bigPt _ _ e _ ∈ _
    rcases le_total v 1 with hv1 | hv1
    · rw [show (v : ℂ) = toBig 0 (sidePoint 0 v) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero] <;> ring,
        bigPt_toBig _ 0 (sidePoint_mem 0 ⟨hv.1, hv1⟩)]
      exact h0 ⟨v, hv.1, hv1⟩
    · rw [show (v : ℂ) = toBig 1 (sidePoint 3 (v - 1)) by
        refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_one, turn_three] <;> ring,
        bigPt_toBig _ 1 (sidePoint_mem 3 (by constructor <;> linarith [hv.2]))]
      exact h1 ⟨v - 1, by linarith, by linarith [hv.2]⟩

/-- A crossing of the curve has one time. -/
theorem circle_eq_vert {s : Sub m × ZMod 4} (hs : (codeSquares he σ).IsStraightLine s) {n : ℤ}
    {z : Circle} (h : (codeSquares he σ).circle s z =
      (codeSquares he σ).pt ((codeSquares he σ).vert (((codeSquares he σ).straight ^ n) s))) :
    z = Circle.exp (-(2 * Real.pi) / (codeSquares he σ).length s * n) := by
  obtain ⟨t, hz, ht⟩ := (codeSquares he σ).exists_circle_time s z
  rw [ht, ← SquareGluing.line_intCast] at h
  obtain ⟨k, hk⟩ := (codeSquares he σ).line_eq_line hs h
  rw [hz]
  refine Circle.exp_eq_exp.2 ⟨-k, ?_⟩
  have hL : ((codeSquares he σ).length s : ℝ) ≠ 0 := by
    exact_mod_cast ((codeSquares he σ).length_pos s).ne'
  rw [show (t : ℝ) = n + k * (codeSquares he σ).length s by linarith]
  push_cast
  field_simp
  ring

/-- **Two curves through neighbouring ends cross transversely there.** -/
theorem IsCurveClass.transverse {E : Set (Fin m × ZMod 4)} (hD : IsCurveClass edge D)
    (hE : IsCurveClass edge E) (hne : ∀ d, edge d ≠ d) {d d' e : Fin m × ZMod 4} (hd : d ∈ D)
    (hd' : d' ∈ E) (he₁ : e ∈ D) (he₂ : (e.1, e.2 + 1) ∈ E) {z z' : Circle}
    (hz : (codeSquares he σ).circle ((d, 0), 0) z = bigPt (facePerm edge he) σ e 0)
    (hz' : (codeSquares he σ).circle ((d', 0), 0) z' = bigPt (facePerm edge he) σ e 0) :
    ((starRingEnd ℂ) (velocity ((codeSquares he σ).circle ((d, 0), 0)) z) *
      velocity ((codeSquares he σ).circle ((d', 0), 0)) z').im ≠ 0 := by
  set S := codeSquares he σ
  have hrot : ∀ j : ℕ, S.rot^[j] ((e, 0), 0) = (((e.1, e.2 + j), 0), 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', ih, rot_zero, sideMap_symm_zero]
      simp [add_assoc]
  obtain ⟨n, j, hj, hnj, hj'⟩ : ∃ (n : ℤ) (j : ℕ), j < 4 ∧
      (S.straight ^ n) ((d, 0), 0) = S.rot^[j] ((e, 0), 0) ∧ j % 2 = 0 := by
    obtain ⟨n, h | h⟩ := hD.exists_time (he := he) (σ := σ) hd he₁
    · exact ⟨n, 0, by norm_num, h, rfl⟩
    · exact ⟨n, 2, by norm_num, by rw [hrot]; exact h, rfl⟩
  obtain ⟨n', j', hj'', hnj', hodd⟩ : ∃ (n : ℤ) (j : ℕ), j < 4 ∧
      (S.straight ^ n) ((d', 0), 0) = S.rot^[j] ((e, 0), 0) ∧ j % 2 = 1 := by
    obtain ⟨n, h | h⟩ := hE.exists_time (he := he) (σ := σ) hd' he₂
    · exact ⟨n, 1, by norm_num, by rw [hrot]; simpa using h, rfl⟩
    · exact ⟨n, 3, by norm_num, by rw [hrot]; simpa [add_assoc, show (1 : ZMod 4) + 2 = 3 from rfl] using h, rfl⟩
  have hv : ∀ j : ℕ, bigPt (facePerm edge he) σ e 0 = S.pt (S.vert (S.rot^[j] ((e, 0), 0))) :=
    fun j => by
    refine Eq.trans ?_ ((S.pt_vert_eq (c := ((e, 0), 0))).2 (S.sameCycle_iterate _ 0 j))
    rw [show (0 : ℂ) = toBig 0 (sidePoint 0 0) by
      refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero] <;> norm_num,
      bigPt_toBig _ 0 (sidePoint_mem 0 (by norm_num))]
    rfl
  refine S.velocity_circle_transverse hj hj'' (by omega) (order_crossing e) hnj hnj'
    (circle_eq_vert (hD.isStraightLine hne hd) ?_) (circle_eq_vert (hE.isStraightLine hne hd') ?_)
  · rw [hnj, hz, hv j]
  · rw [hnj', hz', hv j']

open Classical in
/-- What a point of the axes of the big squares remembers. -/
def axisKey (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin m × ZMod 4) (z : ℂ) :
    Option ((Fin m ⊕ Finset (Fin m × ZMod 4)) ⊕ (Fin m × ZMod 4) × ℝ) :=
  let key (d : Fin m × ZMod 4) (v : ℝ) : (Fin m ⊕ Finset (Fin m × ZMod 4)) ⊕ (Fin m × ZMod 4) × ℝ :=
    if v = 0 then Sum.inl (Sum.inl d.1) else if v = 2 then Sum.inl (Sum.inr {d, edge d})
    else Sum.inr (d, v)
  if z.im = 0 then some (key d z.re) else if z.re = 0 then some (key (d.1, d.2 + 1) z.im) else none

/-- **Halves of arcs meet only at their ends.** -/
theorem bigPt_real_eq {d e : Fin m × ZMod 4} {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 2)
    (hw : w ∈ Icc (0 : ℝ) 2)
    (h : bigPt (facePerm edge he) σ d v = bigPt (facePerm edge he) σ e w) :
    v = w ∧ ((v = 0 ∧ d.1 = e.1) ∨ (v = 2 ∧ (e = d ∨ e = edge d)) ∨ d = e) := by
  classical
  have key := bigPt_congr (axisKey edge) ?_ ?_ ?_
    (show (v : ℂ) ∈ bigSquare from ⟨by simpa using hv, by simp⟩)
    (show (w : ℂ) ∈ bigSquare from ⟨by simpa using hw, by simp⟩) h
  · simp only [axisKey, ofReal_im, ofReal_re, if_true, Option.some.injEq] at key
    split_ifs at key with h1 h2 h3 h4 h5 h6 <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at key
    · exact ⟨h1.trans h2.symm, Or.inl ⟨h1, key⟩⟩
    · refine ⟨h4.trans h6.symm, Or.inr (Or.inl ⟨h4, ?_⟩)⟩
      have := key.symm ▸ Finset.mem_insert_self e {edge e}
      simpa using this
    · exact ⟨key.2, Or.inr (Or.inr key.1)⟩
  · intro d v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [axisKey]
    · simp [axisKey, hv0]
  · intro d v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [axisKey, facePerm_apply, faceNext, he d, Finset.pair_comm]
    · have h2 : v ≠ 2 := by linarith [hv.2]
      simp [axisKey, hv0]
  · intro d v hv
    simp [axisKey, show v ≠ 0 by linarith [hv.1]]

end FloerTheory.BorderedUniqueness.Realise

end
