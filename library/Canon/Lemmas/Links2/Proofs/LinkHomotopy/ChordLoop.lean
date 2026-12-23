/-
Half turns of two points and loops along chords, in the configurations of points of the plane.
-/
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Links2.Proofs.Braid.ConfigurationErasing

/-!
# Half turns and chord loops

Among finitely many points of the plane two points can turn about their midpoint, and one point can
run along the segment to another one, once around it and back.  The full turn of two points is the
loop of one of them around the other, and the half turn of two points carries such loops along.

## Main definitions and results

* `halfTurn`, `fullTurn`, `lassoLoop`: the loops.
* `fullTurn_homotopic_lassoLoop`, `toBraid_lassoLoop`: the relations.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace Published2.Links.ChordLoop

variable {n : ℕ} {a b : Fin n} {w : Fin n → ℂ}

/-- The unit complex number after `θ` half turns. -/
def unit (θ : ℝ) : ℂ := Complex.exp (Real.pi * θ * Complex.I)

theorem norm_unit (θ : ℝ) : ‖unit θ‖ = 1 := by
  rw [unit, ← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

theorem unit_zero : unit 0 = 1 := by simp [unit]

theorem unit_add_one (θ : ℝ) : unit (θ + 1) = -unit θ := by
  rw [unit, unit, show (Real.pi : ℂ) * (θ + 1 : ℝ) * Complex.I = Real.pi * θ * Complex.I +
    Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem unit_two : unit 2 = 1 := by
  rw [show (2 : ℝ) = 0 + 1 + 1 by norm_num, unit_add_one, unit_add_one, unit_zero, neg_neg]

theorem unit_ne_zero (θ : ℝ) : unit θ ≠ 0 := Complex.exp_ne_zero _

theorem continuous_unit : Continuous unit := by
  unfold unit
  fun_prop

/-- A tuple in which two points have moved off the others is injective. -/
theorem injective_of_pair {f : Fin n → ℂ} (hw : Injective w)
    (h : ∀ l, l ≠ a → l ≠ b → f l = w l) (hab : f a ≠ f b)
    (hl : ∀ l, l ≠ a → l ≠ b → f a ≠ w l ∧ f b ≠ w l) : Injective f := by
  have key : ∀ i j, f i = f j → j = a ∨ j = b → i = j := by
    rintro i j e (rfl | rfl)
    · by_contra hi
      rcases eq_or_ne i b with rfl | hib
      · exact hab e.symm
      · exact (hl i hi hib).1 (e.symm.trans (h i hi hib))
    · by_contra hi
      rcases eq_or_ne i a with rfl | hia
      · exact hab e
      · exact (hl i hia hi).2 (e.symm.trans (h i hia hi))
  intro i j e
  by_cases hj : j = a ∨ j = b
  · exact key i j e hj
  by_cases hi : i = a ∨ i = b
  · exact (key j i e.symm hi).symm
  push Not at hi hj
  rw [h i hi.1 hi.2, h j hj.1 hj.2] at e
  exact hw e

/-- The tuple after two of its points have turned about their midpoint by `θ` half turns. -/
def turn (w : Fin n → ℂ) (a b : Fin n) (θ : ℝ) (k : Fin n) : ℂ :=
  if k = a then (w a + w b) / 2 + unit θ * ((w a - w b) / 2)
  else if k = b then (w a + w b) / 2 - unit θ * ((w a - w b) / 2) else w k

theorem turn_left (w : Fin n → ℂ) (a b : Fin n) (θ : ℝ) :
    turn w a b θ a = (w a + w b) / 2 + unit θ * ((w a - w b) / 2) :=
  if_pos rfl

theorem turn_right (w : Fin n → ℂ) (hab : a ≠ b) (θ : ℝ) :
    turn w a b θ b = (w a + w b) / 2 - unit θ * ((w a - w b) / 2) :=
  (if_neg hab.symm).trans (if_pos rfl)

theorem turn_of_ne (w : Fin n → ℂ) (θ : ℝ) {l : Fin n} (ha : l ≠ a) (hb : l ≠ b) :
    turn w a b θ l = w l :=
  (if_neg ha).trans (if_neg hb)

theorem turn_zero (w : Fin n → ℂ) (a b : Fin n) : turn w a b 0 = w := by
  refine funext fun k => ?_
  simp only [turn, unit_zero, one_mul]
  split_ifs with h h'
  · rw [h]; ring
  · rw [h']; ring
  · rfl

/-- Half a turn later the two points have changed places. -/
theorem turn_add_one (w : Fin n → ℂ) (a b : Fin n) (θ : ℝ) :
    turn w a b (θ + 1) = turn w a b θ ∘ Equiv.swap a b := by
  refine funext fun k => ?_
  rw [comp_apply]
  rcases eq_or_ne k a with rfl | ha
  · rw [Equiv.swap_apply_left, turn_left]
    rcases eq_or_ne b k with rfl | hb
    · rw [turn_left]; ring
    · rw [turn_right w hb.symm, unit_add_one]; ring
  rcases eq_or_ne k b with rfl | hb
  · rw [Equiv.swap_apply_right, turn_left, turn_right w ha.symm, unit_add_one]; ring
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb, turn_of_ne w _ ha hb, turn_of_ne w _ ha hb]

theorem turn_one (w : Fin n → ℂ) (a b : Fin n) : turn w a b 1 = w ∘ Equiv.swap a b := by
  have h := turn_add_one w a b 0
  rwa [zero_add, turn_zero] at h

/-- The closed disc with two of the points as antipodes holds no other point. -/
def IsApart (w : Fin n → ℂ) (a b : Fin n) : Prop :=
  ∀ l, l ≠ a → l ≠ b → ‖(w a - w b) / 2‖ < ‖w l - (w a + w b) / 2‖

theorem turn_injective (hw : Injective w) (hab : a ≠ b) (h : IsApart w a b) (θ : ℝ) :
    Injective (turn w a b θ) := by
  have hn : ‖unit θ * ((w a - w b) / 2)‖ = ‖(w a - w b) / 2‖ := by
    rw [norm_mul, norm_unit, one_mul]
  refine injective_of_pair (a := a) (b := b) hw (fun l => turn_of_ne w θ) ?_
    fun l ha hb => ⟨fun e => (h l ha hb).ne ?_, fun e => (h l ha hb).ne ?_⟩
  · rw [turn_left, turn_right w hab, Ne, ← sub_eq_zero]
    rw [show (w a + w b) / 2 + unit θ * ((w a - w b) / 2) - ((w a + w b) / 2 -
      unit θ * ((w a - w b) / 2)) = unit θ * (w a - w b) by ring]
    exact mul_ne_zero (unit_ne_zero θ) (sub_ne_zero.2 (hw.ne hab))
  · rw [← e, turn_left, add_sub_cancel_left, hn]
  · rw [← e, turn_right w hab, sub_sub_cancel_left, norm_neg, hn]

theorem continuous_turn {Z : Type*} [TopologicalSpace Z] {W : Z → Fin n → ℂ} {θ : Z → ℝ}
    (hW : ∀ k, Continuous fun z => W z k) (hθ : Continuous θ) (a b k : Fin n) :
    Continuous fun z => turn (W z) a b (θ z) k := by
  have := hW a
  have := hW b
  have := hW k
  have := continuous_unit.comp hθ
  unfold turn
  split_ifs <;> fun_prop

/-! ### Chord loops -/

/-- How far along the chord the point is at the time `t`. -/
def go (t : ℝ) : ℝ := min 1 (min (3 * t) (3 * (1 - t)))

/-- How far around the end of the chord the point is at the time `t`. -/
def wind (t : ℝ) : ℝ := max 0 (min 1 (3 * t - 1))

theorem go_mem (t : I) : go t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_min (by linarith [t.2.1]) (by linarith [t.2.2])), min_le_left _ _⟩

/-- While the point is on its way it does not wind. -/
theorem unit_wind_or (t : ℝ) : unit (2 * wind t) = 1 ∨ go t = 1 := by
  rcases le_total (3 * t) 1 with h | h
  · left
    rw [wind, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, unit_zero]
  rcases le_total 2 (3 * t) with h' | h'
  · left
    rw [wind, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, unit_two]
  · right
    exact min_eq_left (le_min h (by linarith))

/-- The place at the time `t` of a point that moves from `x` along the segment towards `y`, once
around `y` and back. -/
def chordPt (x y : ℂ) (ε t : ℝ) : ℂ :=
  y + (1 - (1 - ε) * go t : ℝ) * unit (2 * wind t) * (x - y)

theorem go_zero : go 0 = 0 := by simp [go]

theorem go_one : go 1 = 0 := by simp [go]

theorem wind_zero : wind 0 = 0 := by simp [wind]

theorem wind_one : wind 1 = 1 := by norm_num [wind]

theorem continuous_go : Continuous go := by unfold go; fun_prop

theorem continuous_wind : Continuous wind := by unfold wind; fun_prop

variable {x y : ℂ} {ε : ℝ}

theorem chordPt_zero : chordPt x y ε 0 = x := by
  simp [chordPt, go_zero, wind_zero, unit_zero]

theorem chordPt_one : chordPt x y ε 1 = x := by
  simp [chordPt, go_one, wind_one, unit_two]

/-- The share of the chord that is left is positive. -/
theorem le_one_sub_go (h1 : ε ≤ 1) (t : I) : ε ≤ 1 - (1 - ε) * go t := by
  have := go_mem t
  nlinarith [this.1, this.2]

theorem norm_chordPt_sub (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : I) :
    ‖chordPt x y ε t - y‖ = (1 - (1 - ε) * go t) * ‖x - y‖ := by
  rw [chordPt, add_sub_cancel_left, norm_mul, norm_mul, norm_unit, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (h0.trans (le_one_sub_go h1 t))]

/-- The point is on the chord or on the circle around its end. -/
theorem chordPt_mem_segment_or (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : I) :
    chordPt x y ε t ∈ segment ℝ x y ∨ ‖chordPt x y ε t - y‖ = ε * ‖x - y‖ := by
  rcases unit_wind_or t with h | h
  · left
    refine ⟨1 - (1 - ε) * go t, (1 - ε) * go t, h0.trans (le_one_sub_go h1 t),
      mul_nonneg (sub_nonneg.2 h1) (go_mem t).1, by ring, ?_⟩
    rw [chordPt, h, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  · right
    rw [norm_chordPt_sub h0 h1, h]
    ring

/-- The tuple in which the point `a` runs along the chord around the point `b`. -/
def lasso (w : Fin n → ℂ) (a b : Fin n) (ε t : ℝ) : Fin n → ℂ :=
  update w a (chordPt (w a) (w b) ε t)

theorem lasso_self (w : Fin n → ℂ) (a b : Fin n) (ε t : ℝ) :
    lasso w a b ε t a = chordPt (w a) (w b) ε t :=
  update_self ..

theorem lasso_of_ne (w : Fin n → ℂ) (b : Fin n) (ε t : ℝ) {l : Fin n} (h : l ≠ a) :
    lasso w a b ε t l = w l :=
  update_of_ne h ..

theorem lasso_zero (w : Fin n → ℂ) (a b : Fin n) (ε : ℝ) : lasso w a b ε 0 = w := by
  rw [lasso, chordPt_zero, update_eq_self]

theorem lasso_one (w : Fin n → ℂ) (a b : Fin n) (ε : ℝ) : lasso w a b ε 1 = w := by
  rw [lasso, chordPt_one, update_eq_self]

/-- The loop is the same for permuted points. -/
theorem lasso_comp (w : Fin n → ℂ) (e : Equiv.Perm (Fin n)) (a b : Fin n) (ε t : ℝ) :
    lasso (w ∘ e) a b ε t = lasso w (e a) (e b) ε t ∘ e := by
  refine funext fun k => ?_
  rcases eq_or_ne k a with rfl | h
  · exact (lasso_self ..).trans (lasso_self w (e k) (e b) ε t).symm
  · exact (lasso_of_ne _ _ _ _ h).trans (lasso_of_ne w _ ε t (e.injective.ne h)).symm

/-- The chord meets no other point, and neither does the circle around its end. -/
structure IsClear (w : Fin n → ℂ) (a b : Fin n) (ε : ℝ) : Prop where
  notMem : ∀ l, l ≠ a → l ≠ b → w l ∉ segment ℝ (w a) (w b)
  lt : ∀ l, l ≠ a → l ≠ b → ε * ‖w a - w b‖ < ‖w l - w b‖

theorem lasso_injective (hw : Injective w) (hab : a ≠ b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (h : IsClear w a b ε) (t : I) : Injective (lasso w a b ε t) := by
  refine injective_of_pair (a := a) (b := b) hw (fun l ha _ => lasso_of_ne w b ε t ha) ?_
    fun l ha hb => ⟨fun e => ?_, ?_⟩
  · rw [lasso_self, lasso_of_ne _ _ _ _ hab.symm, Ne, ← sub_eq_zero, ← norm_eq_zero,
      norm_chordPt_sub h0.le h1]
    exact (mul_pos (h0.trans_le (le_one_sub_go h1 t))
      (norm_pos_iff.2 (sub_ne_zero.2 (hw.ne hab)))).ne'
  · rw [lasso_self] at e
    rcases chordPt_mem_segment_or (x := w a) (y := w b) h0.le h1 t with h' | h'
    · exact h.notMem l ha hb (e ▸ h')
    · exact (h.lt l ha hb).ne' (e ▸ h')
  · rw [lasso_of_ne _ _ _ _ hab.symm]
    exact hw.ne hb.symm

theorem continuous_lasso {Z : Type*} [TopologicalSpace Z] {W : Z → Fin n → ℂ} {t : Z → ℝ}
    (hW : ∀ k, Continuous fun z => W z k) (ht : Continuous t) (a b : Fin n) (ε : ℝ) (k : Fin n) :
    Continuous fun z => lasso (W z) a b ε (t z) k := by
  have := hW a
  have := hW b
  have := hW k
  have := continuous_unit
  have := continuous_go
  have := continuous_wind
  rcases eq_or_ne k a with rfl | h
  · simp only [lasso_self, chordPt]
    fun_prop
  · simpa only [lasso_of_ne _ _ _ _ h]

/-! ### The full turn of two points is a chord loop -/

/-- The half difference of the two points in the homotopy from the full turn to the chord loop. -/
def halfDiff (x y : ℂ) (ε v t : ℝ) : ℂ :=
  (1 - v * ((1 - ε) * go t) : ℝ) * unit (2 * ((1 - v) * t + v * wind t)) * ((x - y) / 2)

/-- The midpoint of the two points in the homotopy. -/
def midPt (x y : ℂ) (ε v t : ℝ) : ℂ :=
  (x + y) / 2 + v * ((chordPt x y ε t - x) / 2)

theorem norm_halfDiff (h0 : 0 ≤ ε) (v t : I) :
    ‖halfDiff x y ε v t‖ = (1 - v * ((1 - ε) * go t)) * ‖(x - y) / 2‖ := by
  have hv := v.2
  have := go_mem t
  have h : 0 ≤ 1 - v * ((1 - ε) * go t) := by
    have : (1 - ε) * go t ≤ 1 := by nlinarith [this.1, this.2]
    nlinarith [hv.1, hv.2]
  rw [halfDiff, norm_mul, norm_mul, norm_unit, mul_one, Complex.norm_real, Real.norm_of_nonneg h]

theorem norm_chordPt_sub_left_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (t : I) :
    ‖(chordPt x y ε t - x) / 2‖ ≤ ((1 - ε) * go t + 2 * ε) * ‖(x - y) / 2‖ := by
  have hg := go_mem t
  have e : (chordPt x y ε t - x) / 2 =
      ((1 - (1 - ε) * go t : ℝ) * unit (2 * wind t) - 1) * ((x - y) / 2) := by
    rw [chordPt]; ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases unit_wind_or t with h | h
  · rw [h, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 h1) hg.1)]
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_unit, mul_one, norm_one, h, Complex.norm_real, mul_one, sub_sub_cancel,
      Real.norm_of_nonneg h0]
    linarith

/-- The homotopy from the full turn of two points to the chord loop of one of them. -/
def approach (w : Fin n → ℂ) (a b : Fin n) (ε v t : ℝ) (k : Fin n) : ℂ :=
  if k = a then midPt (w a) (w b) ε v t + halfDiff (w a) (w b) ε v t
  else if k = b then midPt (w a) (w b) ε v t - halfDiff (w a) (w b) ε v t else w k

theorem approach_left (w : Fin n → ℂ) (a b : Fin n) (ε v t : ℝ) :
    approach w a b ε v t a = midPt (w a) (w b) ε v t + halfDiff (w a) (w b) ε v t :=
  if_pos rfl

theorem approach_right (w : Fin n → ℂ) (hab : a ≠ b) (ε v t : ℝ) :
    approach w a b ε v t b = midPt (w a) (w b) ε v t - halfDiff (w a) (w b) ε v t :=
  (if_neg hab.symm).trans (if_pos rfl)

theorem approach_of_ne (w : Fin n → ℂ) (ε v t : ℝ) {l : Fin n} (ha : l ≠ a) (hb : l ≠ b) :
    approach w a b ε v t l = w l :=
  (if_neg ha).trans (if_neg hb)

theorem approach_zero (w : Fin n → ℂ) (a b : Fin n) (ε t : ℝ) :
    approach w a b ε 0 t = turn w a b (2 * t) := by
  refine funext fun k => ?_
  simp only [approach, turn, midPt, halfDiff]
  norm_num

theorem approach_one (w : Fin n → ℂ) (hab : a ≠ b) (ε t : ℝ) :
    approach w a b ε 1 t = lasso w a b ε t := by
  refine funext fun k => ?_
  rcases eq_or_ne k a with rfl | ha
  · rw [approach_left, lasso_self, midPt, halfDiff, chordPt]
    simp only [one_mul, sub_self, zero_mul, zero_add, Complex.ofReal_one]
    ring
  rw [lasso_of_ne _ _ _ _ ha]
  rcases eq_or_ne k b with rfl | hb
  · rw [approach_right _ hab, midPt, halfDiff, chordPt]
    simp only [one_mul, sub_self, zero_mul, zero_add, Complex.ofReal_one]
    ring
  · rw [approach_of_ne _ _ _ _ ha hb]

theorem approach_start (w : Fin n → ℂ) (a b : Fin n) (ε v : ℝ) : approach w a b ε v 0 = w := by
  refine funext fun k => ?_
  simp only [approach, midPt, halfDiff, chordPt_zero, go_zero, wind_zero, mul_zero, add_zero,
    sub_zero, unit_zero, sub_self, zero_div, Complex.ofReal_one, one_mul]
  split_ifs with h h'
  · rw [h]; ring
  · rw [h']; ring
  · rfl

theorem approach_end (w : Fin n → ℂ) (a b : Fin n) (ε v : ℝ) : approach w a b ε v 1 = w := by
  refine funext fun k => ?_
  simp only [approach, midPt, halfDiff, chordPt_one, go_one, wind_one, mul_zero, add_zero,
    sub_zero, mul_one, sub_add_cancel, unit_two, sub_self, zero_div, Complex.ofReal_one, one_mul]
  split_ifs with h h'
  · rw [h]; ring
  · rw [h']; ring
  · rfl

theorem approach_injective (hw : Injective w) (hab : a ≠ b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (h : ∀ l, l ≠ a → l ≠ b → (1 + 2 * ε) * ‖(w a - w b) / 2‖ < ‖w l - (w a + w b) / 2‖)
    (v t : I) : Injective (approach w a b ε v t) := by
  have hv := v.2
  have hg := go_mem t
  have hpos : 0 < 1 - v * ((1 - ε) * go t) := by
    have h2 : (1 - ε) * go t ≤ 1 - ε := mul_le_of_le_one_right (sub_nonneg.2 h1) hg.2
    have h3 : 0 ≤ (1 - ε) * go t := mul_nonneg (sub_nonneg.2 h1) hg.1
    nlinarith [hv.1, hv.2]
  have hsum : ‖(v : ℂ) * ((chordPt (w a) (w b) ε t - w a) / 2)‖ + ‖halfDiff (w a) (w b) ε v t‖ ≤
      (1 + 2 * ε) * ‖(w a - w b) / 2‖ := by
    rw [norm_halfDiff h0.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.1]
    have h2 := mul_le_mul_of_nonneg_left
      (norm_chordPt_sub_left_le (x := w a) (y := w b) h0.le h1 t) hv.1
    have h3 : (v : ℝ) * (2 * ε * ‖(w a - w b) / 2‖) ≤ 2 * ε * ‖(w a - w b) / 2‖ :=
      mul_le_of_le_one_left (by positivity) hv.2
    linarith
  refine injective_of_pair (a := a) (b := b) hw (fun l => approach_of_ne w ε v t) ?_
    fun l ha hb => ⟨fun e => (h l ha hb).not_ge ?_, fun e => (h l ha hb).not_ge ?_⟩
  · rw [approach_left, approach_right w hab, Ne, ← sub_eq_zero, add_sub_sub_cancel, ← two_mul]
    refine mul_ne_zero two_ne_zero (norm_ne_zero_iff.1 ?_)
    rw [norm_halfDiff h0.le]
    exact (mul_pos hpos (norm_pos_iff.2
      (div_ne_zero (sub_ne_zero.2 (hw.ne hab)) two_ne_zero))).ne'
  · rw [← e, approach_left, midPt, add_assoc, add_sub_cancel_left]
    exact (norm_add_le _ _).trans hsum
  · rw [← e, approach_right w hab, midPt, add_sub_assoc, add_sub_cancel_left]
    exact (norm_sub_le _ _).trans hsum

/-! ### Loops of configurations -/

open UnorderedConfigurationSpace (continuous_tuple mk_eq_mk_iff)
open EraseStrand (loopClass loopClass_trans)
open ConfigurationSpace (mkMap)

/-- The configurations of `n` points of the plane. -/
abbrev Conf (n : ℕ) : TopCat := TopCat.configurationSpace (Fin n) ℂ

/-- A continuous family of injective tuples as a map to the configurations. -/
def family {Z : Type*} [TopologicalSpace Z] (f : Z → Fin n → ℂ)
    (hf : ∀ k, Continuous fun z => f z k) (hi : ∀ z, Injective (f z)) : C(Z, Conf n) :=
  ⟨fun z => ⟨f z, hi z⟩, continuous_tuple hf⟩

theorem family_eq {Z : Type*} [TopologicalSpace Z] {f : Z → Fin n → ℂ}
    {hf : ∀ k, Continuous fun z => f z k} {hi : ∀ z, Injective (f z)} {z : Z} {w : Conf n}
    (h : f z = w.1) : family f hf hi z = w :=
  Subtype.ext h

theorem mkMap_eq {w w' : Conf n} (e : Equiv.Perm (Fin n)) (h : w'.1 = w.1 ∘ e) :
    mkMap n w' = mkMap n w :=
  (mk_eq_mk_iff.2 ⟨e, h⟩).symm

variable {w : Conf n}

/-- The loop in which the point `a` runs along the chord around the point `b`. -/
def lassoLoop (hab : a ≠ b) (h0 : 0 < ε) (h1 : ε ≤ 1) (h : IsClear w.1 a b ε) : Path w w where
  toContinuousMap := family (fun t : I => lasso w.1 a b ε t)
    (continuous_lasso (W := fun _ => w.1) (fun _ => continuous_const) continuous_subtype_val a b ε)
    (lasso_injective w.2 hab h0 h1 h)
  source' := family_eq (lasso_zero ..)
  target' := family_eq (lasso_one ..)

theorem turn_two (w : Fin n → ℂ) (a b : Fin n) : turn w a b 2 = w := by
  have h := approach_zero w a b 0 1
  rwa [mul_one, approach_end, eq_comm] at h

/-- The full turn of two points about their midpoint. -/
def fullTurn (hab : a ≠ b) (h : IsApart w.1 a b) : Path w w where
  toContinuousMap := family (fun t : I => turn w.1 a b (2 * t))
    (continuous_turn (W := fun _ => w.1) (θ := fun t : I => 2 * (t : ℝ))
      (fun _ => continuous_const) (by fun_prop) a b)
    fun _ => turn_injective w.2 hab h _
  source' := family_eq (by simp [turn_zero])
  target' := family_eq (by simp [turn_two])

/-- The full turn of two points is the loop of one of them around the other. -/
theorem fullTurn_homotopic_lassoLoop (hab : a ≠ b) (hw : IsApart w.1 a b) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (h : IsClear w.1 a b ε)
    (h' : ∀ l, l ≠ a → l ≠ b →
      (1 + 2 * ε) * ‖(w.1 a - w.1 b) / 2‖ < ‖w.1 l - (w.1 a + w.1 b) / 2‖) :
    (fullTurn hab hw).Homotopic (lassoLoop hab h0 h1 h) := by
  have hc : ∀ k, Continuous fun z : I × I => approach w.1 a b ε z.1 z.2 k := fun k => by
    have := continuous_unit
    have := continuous_go
    have := continuous_wind
    simp only [approach, midPt, halfDiff, chordPt]
    split_ifs <;> fun_prop
  refine ⟨⟨⟨family _ hc fun z => approach_injective w.2 hab h0 h1 h' z.1 z.2, fun t => ?_,
    fun t => ?_⟩, ?_⟩⟩
  · exact family_eq (approach_zero w.1 a b ε t)
  · exact family_eq (approach_one w.1 hab ε t)
  · rintro v t (rfl | rfl)
    · exact Eq.trans (Subtype.ext (approach_start ..)) (fullTurn hab hw).source.symm
    · exact Eq.trans (Subtype.ext (approach_end ..)) (fullTurn hab hw).target.symm

/-- The half turn of two points about their midpoint, a loop of configurations without an order. -/
def halfTurn (hab : a ≠ b) (h : IsApart w.1 a b) : Path (mkMap n w) (mkMap n w) where
  toContinuousMap := (mkMap n).comp (family (fun t : I => turn w.1 a b t)
    (continuous_turn (W := fun _ => w.1) (fun _ => continuous_const) continuous_subtype_val a b)
    fun _ => turn_injective w.2 hab h _)
  source' := mkMap_eq 1 (turn_zero ..)
  target' := mkMap_eq (Equiv.swap a b) (turn_one ..)

/-- Forgetting the order of the points, on classes of loops. -/
abbrev toBraid (w : Conf n) : (FundamentalGroup (Conf n) w)ᵐᵒᵖ →*
    (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (mkMap n w))ᵐᵒᵖ :=
  MonoidHom.op (FundamentalGroup.map (mkMap n) w)

theorem toBraid_loopClass_eq {γ : Path w w} {δ : Path (mkMap n w) (mkMap n w)}
    (e : ∀ t, mkMap n (γ t) = δ t) : toBraid w (loopClass γ) = loopClass δ :=
  congrArg loopClass (Path.ext (funext e))

/-- The full turn is the square of the half turn. -/
theorem toBraid_fullTurn (hab : a ≠ b) (h : IsApart w.1 a b) :
    toBraid w (loopClass (fullTurn hab h)) = loopClass (halfTurn hab h) ^ 2 := by
  rw [pow_two, ← loopClass_trans]
  refine toBraid_loopClass_eq fun t => ?_
  rw [Path.trans_apply]
  split_ifs with ht
  · rfl
  · refine mkMap_eq (Equiv.swap a b) ?_
    show turn w.1 a b (2 * t) = turn w.1 a b (2 * t - 1) ∘ _
    rw [← turn_add_one, sub_add_cancel]

/-- The half turn of two points carries the chord loops along. -/
theorem toBraid_lassoLoop {j k : Fin n} (hjk : j ≠ k) (hw : IsApart w.1 j k) (hab : a ≠ b)
    (h0 : 0 < ε) (h1 : ε ≤ 1) (h : IsClear w.1 a b ε)
    (h' : IsClear w.1 (Equiv.swap j k a) (Equiv.swap j k b) ε)
    (hu : ∀ u : I, IsClear (turn w.1 j k u) a b ε) :
    toBraid w (loopClass (lassoLoop hab h0 h1 h)) = loopClass (halfTurn hjk hw) *
      toBraid w (loopClass (lassoLoop ((Equiv.swap j k).injective.ne hab) h0 h1 h')) *
        (loopClass (halfTurn hjk hw))⁻¹ := by
  let F : C(I × I, UnorderedConfigurationSpace (Fin n) ℂ) := (mkMap n).comp
    (family (fun z : I × I => lasso (turn w.1 j k z.1) a b ε z.2)
      (continuous_lasso (W := fun z : I × I => turn w.1 j k z.1)
        (continuous_turn (W := fun _ => w.1) (θ := fun z : I × I => (z.1 : ℝ))
          (fun _ => continuous_const) (by fun_prop) j k)
        (t := fun z : I × I => (z.2 : ℝ)) (by fun_prop) a b ε)
      fun z => lasso_injective (turn_injective w.2 hjk hw _) hab h0 h1 (hu z.1) z.2)
  have hF : ∀ u, F (u, 0) = halfTurn hjk hw u := fun u => mkMap_eq 1 (lasso_zero ..)
  have key := FundamentalGroup.transport_of_freeHomotopy F
    (fun u => (hF u).trans (mkMap_eq 1 (lasso_one ..)).symm)
    ((lassoLoop hab h0 h1 h).map (mkMap n).continuous)
    ((lassoLoop ((Equiv.swap j k).injective.ne hab) h0 h1 h').map (mkMap n).continuous)
    (halfTurn hjk hw) (fun t => (mkMap_eq 1 ?_).symm) (fun t => (mkMap_eq (Equiv.swap j k) ?_).symm)
    fun u => (hF u).symm
  · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, eq_comm,
      eq_mul_inv_iff_mul_eq] at key
    exact eq_mul_inv_of_mul_eq (congrArg MulOpposite.op key).symm
  · show lasso (turn w.1 j k 0) a b ε t = _
    rw [turn_zero]
    rfl
  · show lasso (turn w.1 j k 1) a b ε t = _
    rw [turn_one, lasso_comp]
    rfl

end Published2.Links.ChordLoop
