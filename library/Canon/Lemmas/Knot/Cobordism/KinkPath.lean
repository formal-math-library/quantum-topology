/-
Surfaces swept out by the circle with a kink along a path of its parameter.
-/
import Canon.Lemmas.Knot.Cobordism.KinkRegular

/-!
# Paths of knots between the round circle and the circle with a kink

For a smooth function `κ` of the time that is constant near the times `0` and `1`, the knots
`Knot.kinkLink (κ t)` sweep out a link cobordism `Knot.kinkPathTrace κ`.  Two such paths are
written down:

* `Knot.kinkTouch`, which goes from `0` up to `1/2` and back to `0`, and takes the value `1/2`
  at the time `1/2` only: the round circle is deformed until its projection has a cusp, and then
  comes back, so that the knot is not in general position at exactly one time, and yet begins and
  ends at the round circle;
* `Knot.kinkWiggle`, which goes from `0` to `1`, back to `0` and again to `1`: a kink is made,
  undone and made again, and the knot is not in general position at the times `1/5` and `1/2`
  (and at a third one).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The trace of the knots `kinkLink (κ t)`, for a smooth function `κ` of the time that does not
depend on the time before the time `ε > 0` and after the time `1 - ε`: a link cobordism whose
level at the time `t` is the knot `kinkLink (κ t)`. -/
def kinkPathTrace (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t < ε, κ t = κ 0) (h1 : ∀ t > 1 - ε, κ t = κ 1) :
    LinkCobordism (kinkLink (κ 0)) (kinkLink (κ 1)) :=
  LinkCobordism.ofFamily (fun t => kinkLink (κ t))
    (fun _ => contDiff_kinkSpaceCurve_comp (hκ.comp contDiff_fst) contDiff_snd) hε
    (fun t ht => by rw [h0 t ht]) (fun t ht => by rw [h1 t ht])

/-- The level of the trace at the time `t` is the knot `kinkLink (κ t)`. -/
theorem mem_kinkPathTrace_carrier (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t < ε, κ t = κ 0) (h1 : ∀ t > 1 - ε, κ t = κ 1) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : (x, t) ∈ (kinkPathTrace κ hκ hε h0 h1).carrier ↔ x ∈ (kinkLink (κ t)).carrier :=
  Iff.rfl

/-! ### Up to the cusp and back -/

/-- A path of the parameter of the kink that goes from `0` up to `1/2` and back to `0`. -/
def kinkTouch (t : ℝ) : ℝ :=
  2 * smoothStep (1 / 3) (2 / 3) t * (1 - smoothStep (1 / 3) (2 / 3) t)

/-- The path is smooth. -/
theorem contDiff_kinkTouch : ContDiff ℝ ∞ kinkTouch :=
  (contDiff_const.mul (contDiff_smoothStep _ _)).mul
    (contDiff_const.sub (contDiff_smoothStep _ _))

/-- Up to the time `1/3` the path stays at `0`. -/
theorem kinkTouch_of_le {t : ℝ} (h : t ≤ 1 / 3) : kinkTouch t = 0 := by
  rw [kinkTouch, smoothStep_of_le (by norm_num) h]
  ring

/-- From the time `2/3` on the path stays at `0`. -/
theorem kinkTouch_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : kinkTouch t = 0 := by
  rw [kinkTouch, smoothStep_of_ge (by norm_num) h]
  ring

/-- The path stays between `0` and `1/2`. -/
theorem kinkTouch_mem (t : ℝ) : 0 ≤ kinkTouch t ∧ kinkTouch t ≤ 1 / 2 := by
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) t
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) t
  unfold kinkTouch
  constructor
  · exact mul_nonneg (mul_nonneg zero_le_two h0) (sub_nonneg.2 h1)
  · nlinarith [sq_nonneg (2 * smoothStep (1 / 3) (2 / 3) t - 1)]

/-- The path reaches `1/2` at the time `1/2` only. -/
theorem kinkTouch_eq_half_iff {t : ℝ} : kinkTouch t = 1 / 2 ↔ t = 1 / 2 := by
  refine Iff.trans ?_ (smoothStep_third_eq_half_iff (t := t))
  unfold kinkTouch
  constructor
  · intro h
    have h2 : (2 * smoothStep (1 / 3) (2 / 3) t - 1) ^ 2 = 0 := by linear_combination -2 * h
    have h3 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h2
    linarith
  · intro h
    rw [h]
    norm_num

/-- The surface swept out by the knots `kinkLink (kinkTouch t)`: the round circle is deformed
until its projection has a cusp, and comes back. -/
def kinkTouchTrace : LinkCobordism (kinkLink (kinkTouch 0)) (kinkLink (kinkTouch 1)) :=
  kinkPathTrace kinkTouch contDiff_kinkTouch (ε := 1 / 3) (by norm_num)
    (fun t ht => by rw [kinkTouch_of_le ht.le, kinkTouch_of_le (by norm_num)])
    (fun t ht => by
      rw [kinkTouch_of_ge (by linarith : (2 : ℝ) / 3 ≤ t), kinkTouch_of_ge (by norm_num)])

/-! ### A kink made, undone and made again -/

/-- A path of the parameter of the kink that goes from `0` to `1`, back to `0` and again to
`1`. -/
def kinkWiggle (t : ℝ) : ℝ :=
  smoothStep (1 / 10) (3 / 10) t - smoothStep (2 / 5) (3 / 5) t + smoothStep (7 / 10) (9 / 10) t

/-- The path is smooth. -/
theorem contDiff_kinkWiggle : ContDiff ℝ ∞ kinkWiggle :=
  ((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).add (contDiff_smoothStep _ _)

/-- Up to the time `1/10` the path stays at `0`. -/
theorem kinkWiggle_of_le {t : ℝ} (h : t ≤ 1 / 10) : kinkWiggle t = 0 := by
  rw [kinkWiggle, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- From the time `9/10` on the path stays at `1`. -/
theorem kinkWiggle_of_ge {t : ℝ} (h : 9 / 10 ≤ t) : kinkWiggle t = 1 := by
  rw [kinkWiggle, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
  ring

/-- The path stays between `0` and `1`. -/
theorem kinkWiggle_mem (t : ℝ) : 0 ≤ kinkWiggle t ∧ kinkWiggle t ≤ 1 := by
  have a0 := smoothStep_nonneg (1 / 10) (3 / 10) t
  have a1 := smoothStep_le_one (1 / 10) (3 / 10) t
  have b0 := smoothStep_nonneg (2 / 5) (3 / 5) t
  have b1 := smoothStep_le_one (2 / 5) (3 / 5) t
  have c0 := smoothStep_nonneg (7 / 10) (9 / 10) t
  have c1 := smoothStep_le_one (7 / 10) (9 / 10) t
  unfold kinkWiggle
  rcases le_or_gt t (1 / 2) with h | h
  · rw [smoothStep_of_le (a := 7 / 10) (by norm_num) (by linarith)]
    rcases le_or_gt t (2 / 5) with h' | h'
    · rw [smoothStep_of_le (a := 2 / 5) (by norm_num) h']
      constructor <;> linarith
    · rw [smoothStep_of_ge (a := 1 / 10) (by norm_num) (by linarith)]
      constructor <;> linarith
  · rw [smoothStep_of_ge (a := 1 / 10) (by norm_num) (by linarith)]
    rcases le_or_gt t (7 / 10) with h' | h'
    · rw [smoothStep_of_le (a := 7 / 10) (by norm_num) h']
      constructor <;> linarith
    · rw [smoothStep_of_ge (a := 2 / 5) (by norm_num) (by linarith)]
      constructor <;> linarith

/-- At the time `1/5` the path passes through `1/2`. -/
theorem kinkWiggle_fifth : kinkWiggle (1 / 5) = 1 / 2 := by
  rw [kinkWiggle, smoothStep_of_le (a := 2 / 5) (by norm_num) (by norm_num),
    smoothStep_of_le (a := 7 / 10) (by norm_num) (by norm_num), smoothStep]
  norm_num [Real.smoothTransition_half]

/-- At the time `1/2` the path passes through `1/2` again. -/
theorem kinkWiggle_half : kinkWiggle (1 / 2) = 1 / 2 := by
  rw [kinkWiggle, smoothStep_of_ge (a := 1 / 10) (by norm_num) (by norm_num),
    smoothStep_of_le (a := 7 / 10) (by norm_num) (by norm_num), smoothStep]
  norm_num [Real.smoothTransition_half]

/-- The surface swept out by the knots `kinkLink (kinkWiggle t)`: a kink is made, undone and
made again. -/
def kinkWiggleTrace : LinkCobordism (kinkLink (kinkWiggle 0)) (kinkLink (kinkWiggle 1)) :=
  kinkPathTrace kinkWiggle contDiff_kinkWiggle (ε := 1 / 10) (by norm_num)
    (fun t ht => by rw [kinkWiggle_of_le ht.le, kinkWiggle_of_le (by norm_num)])
    (fun t ht => by
      rw [kinkWiggle_of_ge (by linarith : (9 : ℝ) / 10 ≤ t), kinkWiggle_of_ge (by norm_num)])

end Knot
