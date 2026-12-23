/-
The homotopy classes of the twists of two neighbouring strands.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops
import Canon.Lemmas.Lasagna.CableBraid.Slide.Twist

/-!
# The classes of twists

An exchange followed by the exchange back of the opposite sign retraces its path, so its braid is
trivial.  Of one sign twice, it moves the pair once round: linear interpolation in the disc joins
it to the full turn about the midpoint, for in each half of the movement the two paths have the
first strand on the same side of the line and the second on the other.

## Main results

* `Lasagna.CableBraid.Winding.neighbours_atRank`: strands of successive ranks are neighbours.
* `Lasagna.CableBraid.Winding.mk_twistPath_neg`: opposite signs give the trivial class.
* `Lasagna.CableBraid.Winding.mk_twistPath_neg_one`, `mk_twistPath_one`: equal signs give the
  full turn of the neighbours or its inverse.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A configuration in which the other components rest is given by the places of one component. -/
theorem componentTuple_eq {l : Fin m} {Q : Strand k → ℂ}
    (h : ∀ a, a.1 ≠ l → Q a = a.point) :
    componentTuple l (fun i => Q (Strand.atRank l i)) = Q := funext fun a => by
  rw [componentTuple]
  split_ifs with ha
  · rw [Strand.atRank_rank ha]
  · exact (h a ha).symm

theorem circlePlace_im (t : ℝ) : (circlePlace t).im = Real.sin (Real.pi * t) := by
  rw [circlePlace, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem continuous_circlePlace : Continuous circlePlace :=
  Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

theorem circlePlace_add_two (t : ℝ) : circlePlace (t + 2) = circlePlace t := by
  simp only [circlePlace]
  push_cast
  rw [show (Real.pi : ℂ) * (t + 2) * Complex.I =
    Real.pi * t * Complex.I + 2 * Real.pi * Complex.I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

namespace CableBraid

variable {n : ℕ} {W : Winding m} {ε : ℝ}

theorem flatTurn_one_sub (t : ℝ) : flatTurn (1 - t) = -flatTurn t := by
  have h : ∀ x, Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := fun x => by
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
      add_comm (expNegInvGlue (1 - x))]
    exact div_self (Real.smoothTransition.pos_denom x).ne'
  rw [flatTurn, flatTurn, show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring, h]
  ring

namespace Exchange

/-- An exchange and the exchange back of the opposite sign retrace one path. -/
theorem twistOffset_neg (X : Exchange W n) {l : ℤˣ} (h : l = -X.lift) (t : ℝ) (a : Fin n) :
    X.twistOffset l t a = (X.step (1 - |2 * t - 1|)).offset a 0 := by
  rw [twistOffset]
  rcases le_or_gt t (1 / 2) with ht | ht
  · rw [pathJoin_of_le ht, abs_of_nonpos (by linarith)]
    congr 2
    ring
  rw [pathJoin_of_lt ht, abs_of_nonneg (by linarith)]
  have hp : ∀ s, (X.back l).turnPoint s = -X.turnPoint (-s) := fun s => by
    refine Complex.ext (by simp [turnPoint]) ?_
    simp [turnPoint, liftSign, back, h]
  have hs : (X.step (1 - (2 * t - 1))).turn 0 = -((X.back l).step (2 * t - 1)).turn 0 :=
    flatTurn_one_sub _
  rcases eq_or_ne a X.fst with rfl | h1
  · rw [State.offset_fst,
      show ((X.back l).step (2 * t - 1)).offset X.fst 0 = _ from
        State.offset_snd ((X.back l).step (2 * t - 1)) 0, hp, hs]
    simp [back, step, smul_neg]
  rcases eq_or_ne a X.snd with rfl | h2
  · rw [State.offset_snd,
      show ((X.back l).step (2 * t - 1)).offset X.snd 0 = _ from
        State.offset_fst ((X.back l).step (2 * t - 1)) 0, hp, hs]
    simp [back, step, smul_neg, sub_eq_add_neg]
  rw [State.offset_of_ne _ h1 h2, State.offset_of_ne (X := X.back l) _ h2 h1]
  simp [back, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem twistOffset_of_ne (X : Exchange W n) (l : ℤˣ) (t : ℝ) {a : Fin n} (h1 : a ≠ X.fst)
    (h2 : a ≠ X.snd) : X.twistOffset l t a = (X.level a : ℂ) := by
  simp only [twistOffset, pathJoin]
  split_ifs
  · exact State.offset_of_ne _ h1 h2 0
  · rw [State.offset_of_ne (X := X.back l) _ h2 h1]
    simp [back, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- In a twist the second strand mirrors the first, which is above or below the line according to
the sign and the half of the movement. -/
theorem im_twistOffset (X : Exchange W n) (l : ℤˣ) (t : ℝ) :
    (X.twistOffset l t X.snd).im = -(X.twistOffset l t X.fst).im ∧
      (t ≤ 1 / 2 → 0 ≤ X.liftSign * (X.twistOffset l t X.fst).im) ∧
      (1 / 2 < t → 0 ≤ -(((l : ℤ) : ℝ) * (X.twistOffset l t X.fst).im)) := by
  have hq : ∀ v, 0 ≤ X.half * (1 - flatTurn v ^ 2) := fun v =>
    mul_nonneg X.half_pos.le (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_flatTurn_le v)))
  have hl : ∀ u : ℤˣ, ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rcases le_or_gt t (1 / 2) with ht | ht
  · have e1 : (X.twistOffset l t X.fst).im =
        X.half * (X.liftSign * (1 - flatTurn (2 * t) ^ 2)) := by
      rw [twistOffset, pathJoin_of_le ht, State.offset_fst]
      simp [step, turnPoint]
    have e2 : (X.twistOffset l t X.snd).im =
        -(X.half * (X.liftSign * (1 - flatTurn (2 * t) ^ 2))) := by
      rw [twistOffset, pathJoin_of_le ht, State.offset_snd]
      simp [step, turnPoint]
    refine ⟨by rw [e1, e2], fun _ => ?_, fun h => absurd ht (not_le.2 h)⟩
    rw [e1]
    calc 0 ≤ X.half * (1 - flatTurn (2 * t) ^ 2) := hq _
      _ = (X.liftSign * X.liftSign) * (X.half * (1 - flatTurn (2 * t) ^ 2)) := by
          rw [show X.liftSign * X.liftSign = 1 from hl X.lift, one_mul]
      _ = _ := by ring
  · have e1 : (X.twistOffset l t X.fst).im =
        -(X.half * (((l : ℤ) : ℝ) * (1 - flatTurn (2 * t - 1) ^ 2))) := by
      rw [twistOffset, pathJoin_of_lt ht]
      show (((X.back l).step _).offset (X.back l).snd 0).im = _
      rw [State.offset_snd]
      simp [step, turnPoint, back, liftSign]
    have e2 : (X.twistOffset l t X.snd).im =
        X.half * (((l : ℤ) : ℝ) * (1 - flatTurn (2 * t - 1) ^ 2)) := by
      rw [twistOffset, pathJoin_of_lt ht]
      show (((X.back l).step _).offset (X.back l).fst 0).im = _
      rw [State.offset_fst]
      simp [step, turnPoint, back, liftSign]
    refine ⟨by rw [e1, e2, neg_neg], fun h => absurd h (not_le.2 ht), fun _ => ?_⟩
    rw [e1]
    calc 0 ≤ X.half * (1 - flatTurn (2 * t - 1) ^ 2) := hq _
      _ = (((l : ℤ) : ℝ) * ((l : ℤ) : ℝ)) * (X.half * (1 - flatTurn (2 * t - 1) ^ 2)) := by
          rw [hl, one_mul]
      _ = _ := by ring

/-- Half way through a twist the pair has changed places. -/
theorem twistOffset_half (X : Exchange W n) (l : ℤˣ) (a : Fin n) :
    X.twistOffset l (1 / 2) a = (X.level (Equiv.swap X.fst X.snd a) : ℂ) := by
  rw [twistOffset, pathJoin_of_le le_rfl]
  exact State.offset_of_turn_eq_one _ (fun _ => rfl) (fun _ => flatTurn_of_ge (by norm_num)) a 0

end Exchange

namespace Winding

/-- Strands of successive ranks of one component are neighbours. -/
theorem neighbours_atRank (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) :
    Neighbours (Strand.atRank l (lineFst i)) (Strand.atRank (k := k) l (lineSnd i)) where
  comp_eq := (Strand.fst_atRank l _).trans (Strand.fst_atRank l _).symm
  lt := Strand.point_atRank_lt l i
  outside b hb h1 h2 := by
    rw [Strand.fst_atRank] at hb
    obtain ⟨j, rfl⟩ : ∃ j, Strand.atRank l j = b := ⟨_, Strand.atRank_rank hb⟩
    have hv1 : (j : ℕ) ≠ i := fun e => h1 (congrArg _ (Fin.ext e))
    have hv2 : (j : ℕ) ≠ i + 1 := fun e => h2 (congrArg _ (Fin.ext e))
    rcases lt_or_gt_of_ne hv1 with h | h
    · exact Or.inl (strictMono_componentPlaces l (show j < lineFst i from h))
    · exact Or.inr (strictMono_componentPlaces l
        (show lineSnd i < j from show (i : ℕ) + 1 < j by omega))

variable {hε : 0 < ε} {hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ} {b₁ b₂ : Strand k}
  {hb : Neighbours b₁ b₂} {l l' : ℤˣ}

/-- The points of the offsets of a state make a configuration. -/
theorem tubeCoord_offset_mem (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1)
    (Y : (W.cableExchange hε hpos hb l).State) :
    (fun b => tubeCoord ε (Y.offset (Fintype.equivFin _ b) 0)) ∈ strandConfigurations k := by
  refine ⟨fun b => norm_tubeCoord_lt_one hsmall (Y.offset_mem _ 0), fun b c hbc h => ?_⟩
  have he := congrArg (tubeOffset ε) h
  rw [(tubeOffset_tubeCoord_of_mem (Y.offset_mem _ 0)).2.2,
    (tubeOffset_tubeCoord_of_mem (Y.offset_mem _ 0)).2.2] at he
  by_contra hne
  exact Y.offset_ne (by simp [cableExchange, cableParallels, hbc])
    (fun e => hne ((Fintype.equivFin _).injective e)) he

theorem tubeCoord_level_cableExchange (b : Strand k) :
    tubeCoord ε ((W.cableExchange hε hpos hb l).level (Fintype.equivFin _ b) : ℂ) = b.point := by
  rw [level_cableExchange, Equiv.symm_apply_apply, point_eq_re b]
  exact tubeCoord_tubeOffset_ofReal hε _

theorem toPath_twistPath (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) (u : unitInterval)
    (b : Strand k) :
    ((isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos) (hb := hb) (l := l) (l' := l')
      hsmall).toPath u).1 b =
      tubeCoord ε ((W.cableExchange hε hpos hb l).twistOffset l' u (Fintype.equivFin _ b)) := by
  show W.twistPath hε hpos hb l l' b ((1 + (u : ℝ)) / 2) = _
  rw [twistPath, show 2 * ((1 + (u : ℝ)) / 2) - 1 = u by ring]

/-- **Exchanges of opposite signs give the trivial class.** -/
theorem mk_twistPath_neg (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) :
    Path.Homotopic.Quotient.mk (isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos)
      (hb := hb) (l := l) (l' := -l) hsmall).toPath =
      Path.Homotopic.Quotient.refl _ := by
  set X := W.cableExchange hε hpos hb l
  let v : unitInterval × unitInterval → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (1 - |2 * (p.2 : ℝ) - 1|)
  let H : unitInterval × unitInterval → Strand k → ℂ := fun p b =>
    tubeCoord ε ((X.step (v p)).offset (Fintype.equivFin _ b) 0)
  have hv : Continuous v := by fun_prop
  have hH : Continuous H := continuous_pi fun b => by
    have hc : ContDiff ℝ ∞ fun t : ℝ => (X.step t).offset (Fintype.equivFin _ b) 0 :=
      (Exchange.State.contDiff_offset_family X.step X.contDiff_step.1 X.contDiff_step.2 _).comp
        (f := fun t : ℝ => (t, (0 : ℝ))) (contDiff_id.prodMk contDiff_const)
    refine Continuous.comp' (g := fun t : ℝ => tubeCoord ε ((X.step t).offset _ 0))
      (contDiff_tubeCoord_comp hc hε fun t => ?_).continuous hv
    obtain ⟨h1, h2, -⟩ := tubeOffset_tubeCoord_of_mem
      ((X.step t).offset_mem (Fintype.equivFin _ b) 0)
    exact ⟨h1.trans_le (by nlinarith [Real.pi_pos]), h2.trans_le (by nlinarith [Real.pi_pos])⟩
  have h0 : ∀ p, v p = 0 → ∀ b, H p b = b.point := fun p hp b => by
    show tubeCoord ε ((X.step (v p)).offset _ 0) = _
    rw [hp, Exchange.State.offset_of_turn_eq_neg_one _ (fun _ => rfl)
      (fun _ => flatTurn_of_le (by norm_num))]
    exact tubeCoord_level_cableExchange b
  have hleft : ∀ u b, H (0, u) b = ((isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos)
      (hb := hb) (l := l) (l' := -l) hsmall).toPath u).1 b := fun u b => by
    rw [toPath_twistPath hsmall, Exchange.twistOffset_neg (W.cableExchange hε hpos hb l) (l := -l) rfl]
    simp [H, v, X]
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun p => ⟨H p, tubeCoord_offset_mem hsmall _⟩
    continuous_toFun := hH.subtype_mk _
    map_zero_left := fun u => Subtype.ext (funext (hleft u))
    map_one_left := fun u => Subtype.ext (funext fun b => ?_)
    prop' := fun s u hu => Subtype.ext (funext fun b => ?_) }⟩
  · exact (h0 _ (by simp [v]) b).trans (congrArg Strand.point (CablePerm.onStrands_one b)).symm
  · show H (s, u) b = ((isBraidPath_twistPath hsmall).toPath u).1 b
    rw [← hleft, h0, h0] <;> rcases hu with rfl | rfl <;> simp [v] <;> norm_num

/-- **Exchanges of one sign move the pair round**: the class is that of every path that turns the
neighbours once about their midpoint in the sense of the sign. -/
theorem mk_twistPath_eq_of_turn (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) (c : Fin m)
    (i : Fin (k.2 c + k.1 c - 1))
    (P : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hP : ∀ u : unitInterval, (P u).1 = componentTuple c (exchangePoint (componentPlaces c)
      (lineFst i) (lineSnd i) (circlePlace (-((l : ℤ) : ℝ) * (2 * u))))) :
    Path.Homotopic.Quotient.mk (isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos)
      (hb := neighbours_atRank c i) (l := l) (l' := l) hsmall).toPath =
      Path.Homotopic.Quotient.mk P := by
  set hS := isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos)
      (hb := neighbours_atRank c i) (l := l) (l' := l) hsmall
  set X := W.cableExchange hε hpos (neighbours_atRank c i) l with hX
  let z : unitInterval → ℂ := fun u => circlePlace (-((l : ℤ) : ℝ) * (2 * u))
  let T : unitInterval → Fin (k.2 c + k.1 c) → ℂ := fun u =>
    exchangePoint (componentPlaces c) (lineFst i) (lineSnd i) (z u)
  let S : unitInterval → Fin (k.2 c + k.1 c) → ℂ := fun u j =>
    (hS.toPath u).1 (Strand.atRank c j)
  let B : unitInterval × unitInterval → Fin (k.2 c + k.1 c) → ℂ := fun p j =>
    (1 - (p.1 : ℝ)) • S p.2 j + (p.1 : ℝ) • T p.2 j
  have hinj : Injective (Strand.atRank (k := k) c) := fun x y e => Fin.ext (by
    simpa [Strand.rank_atRank] using congrArg Strand.rank e)
  have hne : ∀ j, j ≠ lineFst i → Fintype.equivFin _ (Strand.atRank c j) ≠ X.fst :=
    fun j h e => h (hinj ((Fintype.equivFin _).injective e))
  have hne' : ∀ j, j ≠ lineSnd i → Fintype.equivFin _ (Strand.atRank c j) ≠ X.snd :=
    fun j h e => h (hinj ((Fintype.equivFin _).injective e))
  have hpl : ∀ j, (componentPlaces (k := k) c j : ℂ) = (Strand.atRank c j).point := fun j =>
    Strand.ofReal_re_point _
  have hrest : ∀ u, componentTuple c (S u) = (hS.toPath u).1 := fun u =>
    componentTuple_eq fun a ha => by
      rw [toPath_twistPath hsmall, X.twistOffset_of_ne _ _ ?_ ?_]
      · exact tubeCoord_level_cableExchange a
      all_goals exact fun e => ha ((congrArg Sigma.fst ((Fintype.equivFin _).injective e)).trans
        (Strand.fst_atRank c _))
  have hSinj : ∀ u, Injective (S u) := fun u x y e =>
    hinj ((hS.toPath u).2.2 _ _ ((Strand.fst_atRank c x).trans (Strand.fst_atRank c y).symm) e)
  -- where the turn is on the line the two paths agree
  have hline : ∀ u, (z u).im = 0 → S u = T u := fun u hu => by
    have hu' : Real.sin (Real.pi * (2 * (u : ℝ))) = 0 := by
      rw [circlePlace_im] at hu
      rcases Int.units_eq_one_or l with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_neg,
          one_mul, neg_mul, mul_neg, Real.sin_neg, neg_eq_zero] at hu <;> exact hu
    obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.1 hu'
    have hq' : (q : ℝ) = 2 * u := by
      rw [mul_comm] at hq
      exact mul_left_cancel₀ Real.pi_ne_zero hq
    have hq0 : 0 ≤ q ∧ q ≤ 2 := by
      constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;> linarith [u.2.1, u.2.2]
    funext j
    show (hS.toPath u).1 (Strand.atRank c j) = _
    rw [toPath_twistPath hsmall]
    by_cases h1 : q = 1
    · subst h1
      have hu2 : (u : ℝ) = 1 / 2 := by push_cast at hq'; linarith
      have hz : z u = -1 := by
        simp only [z, hu2, circlePlace]
        rcases Int.units_eq_one_or l with rfl | rfl <;> simp [Complex.exp_neg]
      simp only [T, hz, exchangePoint_neg_one, hu2, Exchange.twistOffset_half, hpl]
      rw [show Equiv.swap X.fst X.snd (Fintype.equivFin _ (Strand.atRank c j)) =
        Fintype.equivFin _ (Strand.atRank c (Equiv.swap (lineFst i) (lineSnd i) j)) from
          ((hinj.map_swap _ _ _).symm ▸ ((Fintype.equivFin _).injective.map_swap _ _ _)).symm]
      exact tubeCoord_level_cableExchange _
    · have hu2 : (u : ℝ) = 0 ∨ (u : ℝ) = 1 := by
        rcases hq0 with ⟨h0, h2⟩
        interval_cases q <;> push_cast at hq'
        · left; linarith
        · exact absurd rfl h1
        · right; linarith
      have hz : z u = 1 := by
        rcases hu2 with e | e <;> simp only [z, e, circlePlace]
        · simp
        · rcases Int.units_eq_one_or l with rfl | rfl <;>
            simp [Complex.exp_neg, mul_comm (Real.pi : ℂ) 2, Complex.exp_two_pi_mul_I]
      simp only [T, hz, exchangePoint_one, hpl]
      rw [X.twistOffset_end l (by rcases hu2 with e | e <;> rw [e] <;> norm_num)]
      exact tubeCoord_level_cableExchange _
  -- elsewhere one strand is above the line and the other below
  have hB : ∀ p, componentTuple c (B p) ∈ strandConfigurations k := fun p => by
    obtain ⟨r, u⟩ := p
    refine componentTuple_mem (fun j => ?_) ?_
    · refine mem_ball_zero_iff.1 (convex_ball _ _ (mem_ball_zero_iff.2 ((hS.toPath u).2.1 _))
        (mem_ball_zero_iff.2 (norm_exchangePoint_lt_one (abs_componentPlaces_lt_one c) _ _
          (norm_circlePlace _) j)) (by linarith [r.2.2]) r.2.1 (by ring))
    by_cases hz : (z u).im = 0
    · have e : B (r, u) = S u := funext fun j => by
        show (1 - (r : ℝ)) • S u j + (r : ℝ) • T u j = S u j
        rw [← hline u hz, ← add_smul, sub_add_cancel, one_smul]
      rw [e]
      exact hSinj u
    by_cases hr : (r : ℝ) = 0
    · have e : B (r, u) = S u := funext fun j => by simp [B, hr]
      rw [e]
      exact hSinj u
    have hr0 : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 (Ne.symm hr)
    refine injective_of_im (injective_componentPlaces c) (a := lineFst i) (b := lineSnd i)
      (fun j h1 h2 => ?_) ?_
    · have e : S u j = (componentPlaces c j : ℂ) := by
        show (hS.toPath u).1 (Strand.atRank c j) = _
        rw [toPath_twistPath hsmall, X.twistOffset_of_ne _ _ (hne j h1) (hne' j h2), hpl]
        exact tubeCoord_level_cableExchange _
      show (1 - (r : ℝ)) • S u j + (r : ℝ) • T u j = _
      rw [e, show T u j = _ from exchangePoint_of_ne _ h1 h2 _, ← add_smul, sub_add_cancel,
        one_smul]
    obtain ⟨hsnd, hlo, hhi⟩ := X.im_twistOffset l u
    set v := (X.twistOffset l u X.fst).im with hv
    have eA : (S u (lineFst i)).im = ε * Real.tan (v / ε) := by
      show ((hS.toPath u).1 (Strand.atRank c (lineFst i))).im = _
      rw [toPath_twistPath hsmall]
      rfl
    have eA' : (S u (lineSnd i)).im = -(ε * Real.tan (v / ε)) := by
      show ((hS.toPath u).1 (Strand.atRank c (lineSnd i))).im = _
      rw [toPath_twistPath hsmall, ← mul_neg, ← Real.tan_neg, ← neg_div, ← hsnd]
      rfl
    have hvb : |v / ε| < Real.pi / 2 := by
      obtain ⟨-, h2, -⟩ := tubeOffset_tubeCoord_of_mem (X.twistOffset_mem l u X.fst)
      rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε]
      nlinarith [Real.pi_pos]
    have hsin : 0 ≤ (v * (z u).im) * -1 := by
      rw [show z u = circlePlace _ from rfl, circlePlace_im]
      rcases le_or_gt (u : ℝ) (1 / 2) with h | h
      · have hs : 0 ≤ Real.sin (Real.pi * (2 * (u : ℝ))) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by have := u.2.1; positivity)
            (by nlinarith [Real.pi_pos])
        have := hlo h
        rw [show Real.pi * (-((l : ℤ) : ℝ) * (2 * (u : ℝ))) =
          -((l : ℤ) : ℝ) * (Real.pi * (2 * (u : ℝ))) by ring]
        rcases Int.units_eq_one_or l with rfl | rfl <;>
          simp [Exchange.liftSign, hX, cableExchange] at this ⊢ <;> nlinarith
      · have hs : Real.sin (Real.pi * (2 * (u : ℝ))) ≤ 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, u.2.2])
            (by nlinarith [Real.pi_pos])
        have := hhi h
        rw [show Real.pi * (-((l : ℤ) : ℝ) * (2 * (u : ℝ))) =
          -((l : ℤ) : ℝ) * (Real.pi * (2 * (u : ℝ))) by ring]
        rcases Int.units_eq_one_or l with rfl | rfl <;>
          simp at this ⊢ <;> nlinarith
    have hA : 0 ≤ (ε * Real.tan (v / ε)) * (-(z u).im) := by
      rw [abs_lt] at hvb
      rcases lt_trichotomy v 0 with h | h | h
      · have h1 : Real.tan (v / ε) < 0 :=
          Real.tan_neg_of_neg_of_pi_div_two_lt (div_neg_of_neg_of_pos h hε) hvb.1
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hε.le h1.le)
          (by nlinarith)
      · simp [h]
      · have h1 : 0 < Real.tan (v / ε) :=
          Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos h hε) hvb.2
        exact mul_nonneg (mul_nonneg hε.le h1.le) (by nlinarith)
    set h' := (componentPlaces (k := k) c (lineSnd i) - componentPlaces c (lineFst i)) / 2 with hh
    have hh' : 0 < h' := by
      have := componentPlaces_lt (k := k) c i
      rw [hh]; linarith
    show (((1 - (r : ℝ)) • S u (lineFst i) + (r : ℝ) • T u (lineFst i)).im *
      ((1 - (r : ℝ)) • S u (lineSnd i) + (r : ℝ) • T u (lineSnd i)).im) < 0
    simp only [T, Complex.add_im, Complex.smul_im, smul_eq_mul, eA, eA', im_exchangePoint_left,
      im_exchangePoint_right _ (lineFst_ne_lineSnd i), ← hh]
    set A := ε * Real.tan (v / ε)
    set Z := (z u).im
    have hpos' : 0 < ((1 - (r : ℝ)) * A + r * -(Z * h')) * (-Z) := by
      have h1 : 0 ≤ (1 - (r : ℝ)) * (A * -Z) := mul_nonneg (by linarith [r.2.2]) hA
      have h2 : 0 < (r : ℝ) * h' * (Z * Z) := mul_pos (mul_pos hr0 hh') (mul_self_pos.2 hz)
      nlinarith
    have hnz : (1 - (r : ℝ)) * A + r * -(Z * h') ≠ 0 := fun e => hpos'.ne' (by rw [e, zero_mul])
    nlinarith [mul_self_pos.2 hnz]
  have hTc : ∀ j, Continuous fun u : unitInterval => T u j := fun j => by
    have hz : Continuous z :=
      continuous_circlePlace.comp (continuous_const.mul
        (continuous_const.mul continuous_subtype_val))
    show Continuous fun u => exchangePoint _ _ _ (z u) j
    unfold exchangePoint
    split_ifs
    exacts [continuous_const.sub (hz.mul continuous_const),
      continuous_const.add (hz.mul continuous_const), continuous_const]
  have hcB : Continuous fun p => (⟨componentTuple c (B p), hB p⟩ : strandConfigurations k) :=
    Continuous.subtype_mk (continuous_componentTuple c (continuous_pi fun j =>
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (((continuous_apply _).comp (continuous_subtype_val.comp hS.toPath.continuous)).comp
          continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul ((hTc j).comp continuous_snd)))) _
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun p => ⟨componentTuple c (B p), hB p⟩
    continuous_toFun := hcB
    map_zero_left := fun u => Subtype.ext ?_
    map_one_left := fun u => Subtype.ext ?_
    prop' := fun s u hu => Subtype.ext ?_ }⟩
  · show componentTuple c (B (0, u)) = (hS.toPath u).1
    exact (congrArg (componentTuple c) (funext fun j => by simp [B])).trans (hrest u)
  · show componentTuple c (B (1, u)) = (P u).1
    exact (congrArg (componentTuple c) (funext fun j => by simp [B, T, z])).trans (hP u).symm
  · show componentTuple c (B (s, u)) = (hS.toPath u).1
    refine (congrArg (componentTuple c) (funext fun j => ?_)).trans (hrest u)
    have : (z u).im = 0 := by
      rw [show z u = circlePlace _ from rfl, circlePlace_im]
      rcases hu with rfl | rfl <;>
        rcases Int.units_eq_one_or l with rfl | rfl <;> simp [mul_comm Real.pi 2]
    show (1 - (s : ℝ)) • S u j + (s : ℝ) • T u j = S u j
    rw [← hline u this, ← add_smul, sub_add_cancel, one_smul]

/-- Two exchanges of the sign `-1` give the full turn of the neighbours. -/
theorem mk_twistPath_neg_one (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) (c : Fin m)
    (i : Fin (k.2 c + k.1 c - 1)) :
    Path.Homotopic.Quotient.mk (isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos)
      (hb := neighbours_atRank c i) (l := -1) (l' := -1) hsmall).toPath =
      Path.Homotopic.Quotient.mk (neighbourTwist c i) :=
  mk_twistPath_eq_of_turn hsmall c i _ fun u => by simp [neighbourTwist]

/-- Two exchanges of the sign `1` give the inverse of the full turn of the neighbours. -/
theorem mk_twistPath_one (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) (c : Fin m)
    (i : Fin (k.2 c + k.1 c - 1)) :
    Path.Homotopic.Quotient.mk (isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos)
      (hb := neighbours_atRank c i) (l := 1) (l' := 1) hsmall).toPath =
      Path.Homotopic.Quotient.mk (neighbourTwist c i).symm :=
  mk_twistPath_eq_of_turn hsmall c i _ fun u => by
    show componentTuple c (exchangePoint _ _ _ (circlePlace (2 * (1 - (u : ℝ))))) = _
    rw [show 2 * (1 - (u : ℝ)) = -(((1 : ℤˣ) : ℤ) : ℝ) * (2 * u) + 2 by push_cast; ring,
      circlePlace_add_two]

end Winding

end CableBraid

end Lasagna

end
