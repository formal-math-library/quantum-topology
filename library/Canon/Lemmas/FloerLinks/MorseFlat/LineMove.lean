/-
Homeomorphisms of lines and of the plane that move two marked points on each line.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Moves of two points on every line

On the line the points `a.1 ≤ a.2` of `[-r, r]` go to `b.1 ≤ b.2`, linearly between them and the
ends, and nothing moves outside.  When the same gaps collapse for `a` and for `b` this is a
homeomorphism that depends continuously on all data, also where gaps collapse.  So a curve that
meets every horizontal line at most twice goes onto another one of the same shape, also at the
level of a saddle.

## Main definitions

* `FloerLinks.MorseFlat.lineMove`: the move on a line.
* `FloerLinks.MorseFlat.CollapseTogether`: the condition on the data.
* `FloerLinks.MorseFlat.rowMove`, `FloerLinks.MorseFlat.columnMove`: the moves of the plane,
  on each horizontal line and on each vertical one.

## Main results

* `FloerLinks.MorseFlat.lineMove_lineMove`: the inverse move exchanges the data.
* `FloerLinks.MorseFlat.continuous_lineMove`: continuity.
-/

open Set

noncomputable section

namespace FloerLinks.MorseFlat

/-- The number, cut off to `[0, 1]`. -/
def cutUnit (x : ℝ) : ℝ := max 0 (min 1 x)

theorem abs_cutUnit_le (x : ℝ) : |cutUnit x| ≤ 1 :=
  abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (le_max_left _ _), max_le zero_le_one (min_le_left _ _)⟩

theorem cutUnit_of_nonpos {x : ℝ} (h : x ≤ 0) : cutUnit x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem cutUnit_of_one_le {x : ℝ} (h : 1 ≤ x) : cutUnit x = 1 := by
  rw [cutUnit, min_eq_left h, max_eq_right zero_le_one]

theorem mul_cutUnit_div {d n : ℝ} (hd : 0 ≤ d) : d * cutUnit (n / d) = max 0 (min d n) := by
  rcases hd.eq_or_lt with rfl | hd'
  · simp
  · rw [cutUnit, mul_max_of_nonneg _ _ hd, mul_min_of_nonneg _ _ hd, mul_zero, mul_one,
      mul_div_cancel₀ _ hd'.ne']

/-- The move of the line that takes `a.1, a.2` to `b.1, b.2` and keeps everything outside
`[-r, r]`. -/
def lineMove (r : ℝ) (a b : ℝ × ℝ) (x : ℝ) : ℝ :=
  x + ((b.1 - a.1) * cutUnit ((x + r) / (a.1 + r)) +
    ((b.2 - b.1) - (a.2 - a.1)) * cutUnit ((x - a.1) / (a.2 - a.1)) +
    (a.2 - b.2) * cutUnit ((x - a.2) / (r - a.2)))

/-- Two pairs of points in `[-r, r]` with the same gaps collapsed. -/
structure CollapseTogether (r : ℝ) (a b : ℝ × ℝ) : Prop where
  /-- The first pair is in order. -/
  le_left : -r ≤ a.1 ∧ a.1 ≤ a.2 ∧ a.2 ≤ r
  /-- The second pair is in order. -/
  le_right : -r ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ r
  /-- The lower gaps collapse together. -/
  low : a.1 = -r ↔ b.1 = -r
  /-- The middle gaps collapse together. -/
  middle : a.1 = a.2 ↔ b.1 = b.2
  /-- The upper gaps collapse together. -/
  high : a.2 = r ↔ b.2 = r

variable {r x : ℝ} {a b : ℝ × ℝ}

theorem CollapseTogether.symm (h : CollapseTogether r a b) : CollapseTogether r b a :=
  ⟨h.le_right, h.le_left, h.low.symm, h.middle.symm, h.high.symm⟩

theorem lineMove_self : lineMove r a a x = x := by simp [lineMove]

theorem lineMove_of_le_neg (h : CollapseTogether r a b) (hx : x ≤ -r) : lineMove r a b x = x := by
  obtain ⟨h1, h2, h3⟩ := h.le_left
  rw [lineMove, cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-- A term beyond the upper end of its gap. -/
theorem term_of_le {c d y : ℝ} (hd : 0 ≤ d) (hc : d = 0 → c = 0) (hy : d ≤ y) :
    c * cutUnit (y / d) = c := by
  rcases hd.eq_or_lt with e | e
  · rw [hc e.symm, zero_mul]
  · rw [cutUnit_of_one_le ((one_le_div e).2 hy), mul_one]

theorem gap_low (h : CollapseTogether r a b) : a.1 + r = 0 → b.1 - a.1 = 0 := fun e => by
  have ha : a.1 = -r := by linarith
  rw [h.low.1 ha, ha, sub_self]

theorem gap_middle (h : CollapseTogether r a b) :
    a.2 - a.1 = 0 → (b.2 - b.1) - (a.2 - a.1) = 0 := fun e => by
  rw [e, h.middle.1 (by linarith), sub_self, sub_zero]

theorem gap_high (h : CollapseTogether r a b) : r - a.2 = 0 → a.2 - b.2 = 0 := fun e => by
  have ha : a.2 = r := by linarith
  rw [h.high.1 ha, ha, sub_self]

theorem lineMove_of_le (h : CollapseTogether r a b) (hx : r ≤ x) : lineMove r a b x = x := by
  obtain ⟨h1, h2, h3⟩ := h.le_left
  rw [lineMove, term_of_le (by linarith) (gap_low h) (by linarith),
    term_of_le (by linarith) (gap_middle h) (by linarith),
    term_of_le (by linarith) (gap_high h) (by linarith)]
  ring

theorem lineMove_fst (h : CollapseTogether r a b) : lineMove r a b a.1 = b.1 := by
  obtain ⟨h1, h2, h3⟩ := h.le_left
  rw [lineMove, term_of_le (by linarith) (gap_low h) le_rfl,
    cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_self _).le (by linarith)),
    cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

theorem lineMove_snd (h : CollapseTogether r a b) : lineMove r a b a.2 = b.2 := by
  obtain ⟨h1, h2, h3⟩ := h.le_left
  rw [lineMove, term_of_le (by linarith) (gap_low h) (by linarith),
    term_of_le (by linarith) (gap_middle h) le_rfl,
    cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_self _).le (by linarith))]
  ring

/-- The three gaps filled up to a point make up the way to it from `-r`. -/
theorem gaps_eq (h : CollapseTogether r a b) (x : ℝ) :
    (a.1 + r) * cutUnit ((x + r) / (a.1 + r)) +
      (a.2 - a.1) * cutUnit ((x - a.1) / (a.2 - a.1)) +
      (r - a.2) * cutUnit ((x - a.2) / (r - a.2)) = max (-r) (min r x) + r := by
  obtain ⟨h1, h2, h3⟩ := h.le_left
  rw [mul_cutUnit_div (by linarith), mul_cutUnit_div (by linarith), mul_cutUnit_div (by linarith)]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The move as a sum of the three stretched gaps and the part outside. -/
theorem lineMove_eq (h : CollapseTogether r a b) (x : ℝ) :
    lineMove r a b x = (x - max (-r) (min r x)) + (-r +
      ((b.1 + r) * cutUnit ((x + r) / (a.1 + r)) +
        (b.2 - b.1) * cutUnit ((x - a.1) / (a.2 - a.1)) +
        (r - b.2) * cutUnit ((x - a.2) / (r - a.2)))) := by
  rw [lineMove]
  linear_combination (-1 : ℝ) * gaps_eq h x

/-- The move is strictly increasing. -/
theorem strictMono_lineMove (h : CollapseTogether r a b) : StrictMono (lineMove r a b) := by
  intro x y hxy
  obtain ⟨h1, h2, h3⟩ := h.le_left
  obtain ⟨k1, k2, k3⟩ := h.le_right
  have hu : Monotone cutUnit := fun u v huv => max_le_max le_rfl (min_le_min le_rfl huv)
  have m1 : (b.1 + r) * cutUnit ((x + r) / (a.1 + r)) ≤
      (b.1 + r) * cutUnit ((y + r) / (a.1 + r)) :=
    mul_le_mul_of_nonneg_left (hu (div_le_div_of_nonneg_right (by linarith) (by linarith)))
      (by linarith)
  have m2 : (b.2 - b.1) * cutUnit ((x - a.1) / (a.2 - a.1)) ≤
      (b.2 - b.1) * cutUnit ((y - a.1) / (a.2 - a.1)) :=
    mul_le_mul_of_nonneg_left (hu (div_le_div_of_nonneg_right (by linarith) (by linarith)))
      (by linarith)
  have m3 : (r - b.2) * cutUnit ((x - a.2) / (r - a.2)) ≤
      (r - b.2) * cutUnit ((y - a.2) / (r - a.2)) :=
    mul_le_mul_of_nonneg_left (hu (div_le_div_of_nonneg_right (by linarith) (by linarith)))
      (by linarith)
  have m0 : x - max (-r) (min r x) ≤ y - max (-r) (min r y) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  by_contra hcon
  rw [not_lt] at hcon
  rw [lineMove_eq h, lineMove_eq h] at hcon
  have e0 : x - max (-r) (min r x) = y - max (-r) (min r y) := by linarith
  -- equal stretched gaps mean equal gaps
  have key : ∀ {c d u v : ℝ}, (d = 0 ↔ c = 0) → c * u ≤ c * v → c * v ≤ c * u → d * u = d * v :=
    fun {c d u v} hcd huv hvu => by
      rcases eq_or_ne c 0 with e | e
      · rw [hcd.2 e, zero_mul, zero_mul]
      · rw [mul_left_cancel₀ e (le_antisymm huv hvu)]
  have e1 := key (c := b.1 + r) (d := a.1 + r)
    ⟨fun e => by linarith [h.low.1 (by linarith)], fun e => by linarith [h.low.2 (by linarith)]⟩
    m1 (by linarith)
  have e2 := key (c := b.2 - b.1) (d := a.2 - a.1)
    ⟨fun e => by linarith [h.middle.1 (by linarith)],
      fun e => by linarith [h.middle.2 (by linarith)]⟩ m2 (by linarith)
  have e3 := key (c := r - b.2) (d := r - a.2)
    ⟨fun e => by linarith [h.high.1 (by linarith)], fun e => by linarith [h.high.2 (by linarith)]⟩
    m3 (by linarith)
  linarith [gaps_eq h x, gaps_eq h y]

/-- A term of the inverse move is that of the move. -/
theorem cutUnit_moved (h : CollapseTogether r a b) {p q p' q' : ℝ} (hp : lineMove r a b p = p')
    (hq : lineMove r a b q = q') (hpq : p < q) (hlin : ∀ z ∈ Icc p q,
      lineMove r a b z = p' + (q' - p') * ((z - p) / (q - p))) (x : ℝ) :
    cutUnit ((lineMove r a b x - p') / (q' - p')) = cutUnit ((x - p) / (q - p)) := by
  have hpq' : p' < q' := hp ▸ hq ▸ strictMono_lineMove h hpq
  rcases le_or_gt x p with hx | hx
  · have := (strictMono_lineMove h).monotone hx
    rw [hp] at this
    rw [cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  rcases le_or_gt q x with hx' | hx'
  · have := (strictMono_lineMove h).monotone hx'
    rw [hq] at this
    rw [cutUnit_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
      cutUnit_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  rw [hlin x ⟨hx.le, hx'.le⟩]
  congr 1
  field_simp [show q' - p' ≠ 0 by linarith]
  ring

/-- The inverse move exchanges the data. -/
theorem lineMove_lineMove (h : CollapseTogether r a b) (x : ℝ) :
    lineMove r b a (lineMove r a b x) = x := by
  obtain ⟨h1, h2, h3⟩ := h.le_left
  have hfst := lineMove_fst h
  have hsnd := lineMove_snd h
  have hlow := lineMove_of_le_neg h (le_refl (-r))
  have hhigh := lineMove_of_le h (le_refl r)
  have t1 : (a.1 - b.1) * cutUnit ((lineMove r a b x + r) / (b.1 + r)) =
      (a.1 - b.1) * cutUnit ((x + r) / (a.1 + r)) := by
    rcases h1.eq_or_lt with e | e
    · rw [show a.1 - b.1 = 0 by rw [h.low.1 e.symm]; linarith, zero_mul, zero_mul]
    have := cutUnit_moved h hlow hfst e (fun z hz => ?_) x
    · simpa only [sub_neg_eq_add] using congrArg ((a.1 - b.1) * ·) this
    rw [lineMove_eq h, mul_comm (b.1 - -r), max_eq_right (le_min (by linarith) hz.1),
      min_eq_right (by linarith [hz.2]), cutUnit, cutUnit_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) (by linarith) :
          (z - a.1) / (a.2 - a.1) ≤ 0),
      cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) (by linarith)),
      min_eq_right ((div_le_one (by linarith)).2 (by linarith [hz.2])),
      max_eq_right (div_nonneg (by linarith [hz.1]) (by linarith))]
    simp only [sub_neg_eq_add]
    ring
  have t2 : ((a.2 - a.1) - (b.2 - b.1)) * cutUnit ((lineMove r a b x - b.1) / (b.2 - b.1)) =
      ((a.2 - a.1) - (b.2 - b.1)) * cutUnit ((x - a.1) / (a.2 - a.1)) := by
    rcases h2.eq_or_lt with e | e
    · rw [show (a.2 - a.1) - (b.2 - b.1) = 0 by rw [h.middle.1 e, e]; ring, zero_mul, zero_mul]
    refine congrArg (_ * ·) (cutUnit_moved h hfst hsnd e (fun z hz => ?_) x)
    rw [lineMove_eq h, max_eq_right (le_min (by linarith) (by linarith [hz.1])),
      min_eq_right (by linarith [hz.2]),
      term_of_le (by linarith) (fun e' => by linarith [h.low.1 (by linarith)]) (by linarith [hz.1]),
      cutUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.2]) (by linarith) :
        (z - a.2) / (r - a.2) ≤ 0),
      cutUnit, min_eq_right ((div_le_one (by linarith)).2 (by linarith [hz.2])),
      max_eq_right (div_nonneg (by linarith [hz.1]) (by linarith))]
    ring
  have t3 : (b.2 - a.2) * cutUnit ((lineMove r a b x - b.2) / (r - b.2)) =
      (b.2 - a.2) * cutUnit ((x - a.2) / (r - a.2)) := by
    rcases h3.eq_or_lt with e | e
    · rw [show b.2 - a.2 = 0 by rw [h.high.1 e, e]; ring, zero_mul, zero_mul]
    refine congrArg (_ * ·) (cutUnit_moved h hsnd hhigh e (fun z hz => ?_) x)
    rw [lineMove_eq h, max_eq_right (le_min (by linarith) (by linarith [hz.1])),
      min_eq_right (by linarith [hz.2]),
      term_of_le (by linarith) (fun e' => by linarith [h.low.1 (by linarith)]) (by linarith [hz.1]),
      term_of_le (by linarith) (fun e' => by linarith [h.middle.1 (by linarith)])
        (by linarith [hz.1]),
      cutUnit, min_eq_right ((div_le_one (by linarith)).2 (by linarith [hz.2])),
      max_eq_right (div_nonneg (by linarith [hz.1]) (by linarith))]
    ring
  rw [lineMove, t1, t2, t3, lineMove]
  ring

/-- A product with a bounded factor, continuous where the other factor is not zero. -/
theorem continuous_mul_cutUnit {ι : Type*} [TopologicalSpace ι] {c n d : ι → ℝ}
    (hc : Continuous c) (hn : Continuous n) (hd : Continuous d) (h : ∀ j, d j = 0 → c j = 0) :
    Continuous fun j => c j * cutUnit (n j / d j) := by
  refine continuous_iff_continuousAt.2 fun i => ?_
  by_cases hi : d i = 0
  · rw [ContinuousAt, h i hi, zero_mul]
    refine squeeze_zero_norm (a := fun j => |c j|) (fun j => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cutUnit_le _)
    · simpa [h i hi] using hc.abs.tendsto i
  · exact hc.continuousAt.mul
      (continuousAt_const.max (continuousAt_const.min (hn.continuousAt.div hd.continuousAt hi)))

/-- The move is continuous in all data, also where gaps collapse. -/
theorem continuous_lineMove {ι : Type*} [TopologicalSpace ι] {r x : ι → ℝ} {a b : ι → ℝ × ℝ}
    (hr : Continuous r) (ha : Continuous a) (hb : Continuous b) (hx : Continuous x)
    (h : ∀ j, CollapseTogether (r j) (a j) (b j)) :
    Continuous fun j => lineMove (r j) (a j) (b j) (x j) :=
  hx.add (((continuous_mul_cutUnit (hb.fst.sub ha.fst) (hx.add hr) (ha.fst.add hr)
    fun j => gap_low (h j)).add (continuous_mul_cutUnit ((hb.snd.sub hb.fst).sub
      (ha.snd.sub ha.fst)) (hx.sub ha.fst) (ha.snd.sub ha.fst) fun j => gap_middle (h j))).add
    (continuous_mul_cutUnit (ha.snd.sub hb.snd) (hx.sub ha.snd) (hr.sub ha.snd)
      fun j => gap_high (h j)))

/-- The plane moved on each horizontal line by the data of its height. -/
def rowMove (r : ℝ → ℝ) (a b : ℝ → ℝ × ℝ) (hr : Continuous r) (ha : Continuous a)
    (hb : Continuous b) (h : ∀ s, CollapseTogether (r s) (a s) (b s)) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (lineMove (r p.2) (a p.2) (b p.2) p.1, p.2)
  invFun p := (lineMove (r p.2) (b p.2) (a p.2) p.1, p.2)
  left_inv p := Prod.ext (lineMove_lineMove (h p.2) p.1) rfl
  right_inv p := Prod.ext (lineMove_lineMove (h p.2).symm p.1) rfl
  continuous_toFun := (continuous_lineMove (hr.comp continuous_snd) (ha.comp continuous_snd)
    (hb.comp continuous_snd) continuous_fst fun p => h p.2).prodMk continuous_snd
  continuous_invFun := (continuous_lineMove (hr.comp continuous_snd) (hb.comp continuous_snd)
    (ha.comp continuous_snd) continuous_fst fun p => (h p.2).symm).prodMk continuous_snd

/-- The plane moved on each vertical line by the data of its place. -/
def columnMove (r : ℝ → ℝ) (a b : ℝ → ℝ × ℝ) (hr : Continuous r) (ha : Continuous a)
    (hb : Continuous b) (h : ∀ s, CollapseTogether (r s) (a s) (b s)) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.prodComm ℝ ℝ).trans ((rowMove r a b hr ha hb h).trans (Homeomorph.prodComm ℝ ℝ))

end FloerLinks.MorseFlat

end
