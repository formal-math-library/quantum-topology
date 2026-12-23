import Canon.Lemmas.Braid.Geometric

/-!
# The configuration path of a braid word with slides

A word in the Artin generators and their inverses is performed by `n` points of the plane that
start at real base points `x 0 < x 1 < ⋯ < x (n - 1)`: for a letter `(p, b)` the point at `x p`
slides along the real axis to the distance `2 * δ p` from `x (p + 1)`, the two points make half a
turn about their midpoint, and the point that is then on the left slides back to `x p`. The
other points stand still. For `x k = k` and `2 * δ p = 1` there are no slides, and the path is
the one of `Braid.strand` with the half turn confined to the middle third of its time.

The parameters `(x, δ)` are *admissible* when `x` is strictly increasing, `δ` is positive and
the slides have positive length; the path depends smoothly on them.

## Main definitions

* `Kontsevich.Plat.IsAdmissible x δ`: admissible parameters.
* `Kontsevich.Plat.letterMove x δ a k s`: the position at time `s` of the point that starts at
  `x k` during the letter `a`.
* `Kontsevich.Plat.wordStrand x δ w k t`: the position at depth `t` of the strand that starts at
  `x k` at the top; the letters are performed from the top down, one unit of depth each.
* `Kontsevich.Plat.wordPath x δ w j t`: the position at height `t` of the strand that starts at
  `x j` at the bottom, the word being performed between the heights `-1` and `1`.

## Main statements

* `Kontsevich.Plat.wordStrand_injective`, `Kontsevich.Plat.wordPath_injective`: for admissible
  parameters distinct strands are at distinct points at every time.
* `Kontsevich.Plat.wordStrand_of_length_le`, `Kontsevich.Plat.wordPath_of_one_le`: the
  permutation of the path is the permutation of the braid of the word.
* `Kontsevich.Plat.contDiff_wordStrand`, `Kontsevich.Plat.contDiff_wordPath`: smoothness in the
  time and the parameters together.
-/

open scoped ContDiff

namespace Kontsevich.Plat

open Braid

variable {n : ℕ}

/-- The length of the slide of a letter at `p`: the distance from `x p` to the point at distance
`2 * δ p` to the left of `x (p + 1)`. -/
def slideLength (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (p : Fin (n - 1)) : ℝ :=
  x ⟨p.val + 1, by omega⟩ - 2 * δ p - x ⟨p.val, by omega⟩

/-- The parameters `(x, δ)` of a word path are *admissible*: the base points `x` increase
strictly, the radii `δ` are positive, and every slide has positive length, that is
`2 * δ p < x (p + 1) - x p`. -/
structure IsAdmissible (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) : Prop where
  /-- The base points increase strictly. -/
  strictMono : StrictMono x
  /-- The radii of the half turns are positive. -/
  pos : ∀ p, 0 < δ p
  /-- The slides have positive length. -/
  slide_pos : ∀ p, 0 < slideLength x δ p

/-- The point of the plane occupied at time `s` of the letter `a = (p, b)` by the point that
starts at `x k`. In the first third of the unit of time the point from `x p` slides to
`x (p + 1) - 2 * δ p`; in the second third it and the point at `x (p + 1)` stay opposite to each
other on the circle of radius `δ p` about `x (p + 1) - δ p` and turn through
`Braid.turnAngle b`; in the last third the point now on the left slides to `x p`. Every other
point stays at `x k`. The three motions follow `Real.smoothTransition`, so the point is at rest
outside the open unit interval of time. -/
noncomputable def letterMove (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    (k : Fin n) (s : ℝ) : ℂ :=
  if k.val = a.1.val then
    (x k : ℂ) + (Real.smoothTransition (3 * s) : ℂ) * (slideLength x δ a.1 : ℂ) +
      (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I))
  else if k.val = a.1.val + 1 then
    (x k : ℂ) - (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) -
      (Real.smoothTransition (3 * s - 2) : ℂ) * (slideLength x δ a.1 : ℂ)
  else (x k : ℂ)

/-- The strand that starts at the base point `x k` in the path of the word `w`:
`wordStrand x δ w k t` is the point of the plane that it occupies at depth `t` below the top.
The first letter of `w` acts between the depths `0` and `1`, the second between `1` and `2`,
and so on, each by `letterMove` on the points that are then at its two places. -/
noncomputable def wordStrand (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) :
    List (Fin (n - 1) × Bool) → Fin n → ℝ → ℂ
  | [], k, _ => (x k : ℂ)
  | a :: w, k, t =>
    if t ≤ 1 then letterMove x δ a k t
    else wordStrand x δ w (BraidGroup.adjSwap n a.1 k) (t - 1)

/-- The strand that starts at the base point `x j` at the bottom in the path of the word `w`
performed between the heights `-1` and `1`: `wordPath x δ w j t` is the point of the plane that
it occupies at height `t`. The word is read from the top down, its letters take equal shares of
the height, and the strand ends at the top at `x (τ j)` for the permutation `τ` of the braid of
`w`. -/
noncomputable def wordPath (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (w : List (Fin (n - 1) × Bool))
    (j : Fin n) (t : ℝ) : ℂ :=
  wordStrand x δ w (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) j)
    ((1 - t) * w.length / 2)

variable {x : Fin n → ℝ} {δ : Fin (n - 1) → ℝ}

/-! ### The move of a letter -/

/-- The path of the point that starts at the left place `p` of the letter `(p, b)`. -/
theorem letterMove_left (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    {k : Fin n} (hk : k.val = a.1.val) (s : ℝ) :
    letterMove x δ a k s =
      (x k : ℂ) + (Real.smoothTransition (3 * s) : ℂ) * (slideLength x δ a.1 : ℂ) +
        (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) := by
  simp [letterMove, hk]

/-- The path of the point that starts at the right place `p + 1` of the letter `(p, b)`. -/
theorem letterMove_right (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    {k : Fin n} (hk : k.val = a.1.val + 1) (s : ℝ) :
    letterMove x δ a k s =
      (x k : ℂ) - (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) -
        (Real.smoothTransition (3 * s - 2) : ℂ) * (slideLength x δ a.1 : ℂ) := by
  simp [letterMove, hk]

/-- A point that is at neither place of a letter does not move. -/
theorem letterMove_other (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    {k : Fin n} (hk : k.val ≠ a.1.val) (hk' : k.val ≠ a.1.val + 1) (s : ℝ) :
    letterMove x δ a k s = (x k : ℂ) := by
  simp [letterMove, hk, hk']

/-- The base point at the right place of a letter, in terms of the one at its left place. -/
theorem base_succ_eq_add_slideLength (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (p : Fin (n - 1)) :
    x ⟨p.val + 1, by omega⟩ = x ⟨p.val, by omega⟩ + slideLength x δ p + 2 * δ p := by
  rw [slideLength]
  ring

/-- Before a letter a point is at its base point. -/
theorem letterMove_of_nonpos (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    (k : Fin n) {s : ℝ} (hs : s ≤ 0) : letterMove x δ a k s = (x k : ℂ) := by
  by_cases hk : k.val = a.1.val
  · rw [letterMove_left x δ a hk, exp_turnAngle_of_nonpos _ (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · by_cases hk' : k.val = a.1.val + 1
    · rw [letterMove_right x δ a hk', exp_turnAngle_of_nonpos _ (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
    · exact letterMove_other x δ a hk hk' s

/-- After the letter `(p, b)` a point is at the base point that the transposition of `p` and
`p + 1` assigns to its starting place. -/
theorem letterMove_of_one_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    (k : Fin n) {s : ℝ} (hs : 1 ≤ s) :
    letterMove x δ a k s = (x (BraidGroup.adjSwap n a.1 k) : ℂ) := by
  have hl : a.1.val < n := Nat.lt_of_lt_pred a.1.isLt
  have hr : a.1.val + 1 < n := Nat.add_lt_of_lt_sub a.1.isLt
  have hsucc : x ⟨a.1.val + 1, hr⟩ = x ⟨a.1.val, hl⟩ + slideLength x δ a.1 + 2 * δ a.1 :=
    base_succ_eq_add_slideLength x δ a.1
  by_cases hk : k.val = a.1.val
  · have h1 : x (BraidGroup.adjSwap n a.1 k) = x ⟨a.1.val + 1, hr⟩ :=
      congrArg x (Fin.ext (adjSwap_val_left a.1 hk))
    have h2 : x k = x ⟨a.1.val, hl⟩ := congrArg x (Fin.ext hk)
    rw [letterMove_left x δ a hk, exp_turnAngle_of_one_le _ (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), h1, hsucc, h2]
    push_cast
    ring
  · by_cases hk' : k.val = a.1.val + 1
    · have h1 : x (BraidGroup.adjSwap n a.1 k) = x ⟨a.1.val, hl⟩ :=
        congrArg x (Fin.ext (adjSwap_val_right a.1 hk'))
      have h2 : x k = x ⟨a.1.val + 1, hr⟩ := congrArg x (Fin.ext hk')
      rw [letterMove_right x δ a hk', exp_turnAngle_of_one_le _ (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), h1, h2, hsucc]
      push_cast
      ring
    · have h1 : BraidGroup.adjSwap n a.1 k = k := Fin.ext (adjSwap_val_other a.1 hk hk')
      rw [letterMove_other x δ a hk hk', h1]

/-- In the first third of a letter the point from its left place slides along the real axis. -/
theorem letterMove_left_of_le_third (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val) {s : ℝ} (hs : s ≤ 1 / 3) :
    letterMove x δ a k s =
      (x k : ℂ) + (Real.smoothTransition (3 * s) : ℂ) * (slideLength x δ a.1 : ℂ) := by
  rw [letterMove_left x δ a hk, exp_turnAngle_of_nonpos _ (by linarith)]
  simp

/-- From the first third of a letter on, the point from its left place is on the circle of the
half turn: its slide is over. -/
theorem letterMove_left_of_third_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val) {s : ℝ} (hs : 1 / 3 ≤ s) :
    letterMove x δ a k s = (x k : ℂ) + (slideLength x δ a.1 : ℂ) +
      (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) := by
  rw [letterMove_left x δ a hk, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

/-- Up to the second third of a letter the point from its right place is on the circle of the
half turn: its slide has not begun. -/
theorem letterMove_right_of_le_two_thirds (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val + 1) {s : ℝ} (hs : s ≤ 2 / 3) :
    letterMove x δ a k s = (x k : ℂ) -
      (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) := by
  rw [letterMove_right x δ a hk, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- In the last third of a letter the point from its right place slides along the real axis. -/
theorem letterMove_right_of_two_thirds_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1) × Bool) {k : Fin n} (hk : k.val = a.1.val + 1) {s : ℝ} (hs : 2 / 3 ≤ s) :
    letterMove x δ a k s = (x k : ℂ) - 2 * (δ a.1 : ℂ) -
      (Real.smoothTransition (3 * s - 2) : ℂ) * (slideLength x δ a.1 : ℂ) := by
  rw [letterMove_right x δ a hk, exp_turnAngle_of_one_le _ (by linarith)]
  ring

/-- The difference of the two moving points of a letter: during the half turn (the second third
of the time) it is `-2 * δ p` times the exponential of the turning angle. -/
theorem letterMove_left_sub_right (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1) × Bool) {k k' : Fin n} (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1)
    (s : ℝ) :
    letterMove x δ a k s - letterMove x δ a k' s =
      -((1 - (Real.smoothTransition (3 * s) : ℂ) - (Real.smoothTransition (3 * s - 2) : ℂ)) *
          (slideLength x δ a.1 : ℂ)) -
        2 * (δ a.1 : ℂ) * Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I) := by
  have h2 : x k = x ⟨a.1.val, Nat.lt_of_lt_pred a.1.isLt⟩ := congrArg x (Fin.ext hk)
  have h2' : x k' = x ⟨a.1.val + 1, Nat.add_lt_of_lt_sub a.1.isLt⟩ := congrArg x (Fin.ext hk')
  rw [letterMove_left x δ a hk, letterMove_right x δ a hk', h2, h2', base_succ_eq_add_slideLength x δ a.1]
  push_cast
  ring

/-- During the half turn of a letter at `p` the difference of the two moving points is
`-2 * δ p` times the exponential of the turning angle. -/
theorem letterMove_left_sub_right_of_mem (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1) × Bool) {k k' : Fin n} (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1)
    {s : ℝ} (hs : 1 / 3 ≤ s) (hs' : s ≤ 2 / 3) :
    letterMove x δ a k s - letterMove x δ a k' s =
      -(2 * (δ a.1 : ℂ) * Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) := by
  rw [letterMove_left_sub_right x δ a hk hk', Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- The imaginary part of a point during a letter at `p` is at most `δ p` in absolute value. -/
theorem abs_letterMove_im_le (x : Fin n → ℝ) {δ : Fin (n - 1) → ℝ} (a : Fin (n - 1) × Bool)
    (hδ : 0 ≤ δ a.1) (k : Fin n) (s : ℝ) : |(letterMove x δ a k s).im| ≤ δ a.1 := by
  have hE := abs_le.1 (abs_im_exp_turnAngle_le a.2 (3 * s - 1))
  by_cases hk : k.val = a.1.val
  · rw [letterMove_left x δ a hk]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, zero_mul, mul_zero, add_zero, zero_add, zero_sub,
      Complex.sub_re, Complex.one_re]
    rw [abs_le]
    constructor <;> nlinarith [hE.1, hE.2]
  · by_cases hk' : k.val = a.1.val + 1
    · rw [letterMove_right x δ a hk']
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.one_im, zero_mul, mul_zero, add_zero, zero_sub, sub_zero, Complex.sub_re,
        Complex.one_re]
      rw [abs_le]
      constructor <;> nlinarith [hE.1, hE.2]
    · rw [letterMove_other x δ a hk hk', Complex.ofReal_im, abs_zero]
      exact hδ

/-- The move of a letter depends smoothly on the parameters and the time together. -/
theorem contDiff_letterMove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Fin n → ℝ} {D : E → Fin (n - 1) → ℝ} {S : E → ℝ} (hX : ContDiff ℝ ∞ X)
    (hD : ContDiff ℝ ∞ D) (hS : ContDiff ℝ ∞ S) (a : Fin (n - 1) × Bool) (k : Fin n) :
    ContDiff ℝ ∞ fun e => letterMove (X e) (D e) a k (S e) := by
  have hXk : ∀ k, ContDiff ℝ ∞ fun e => ((X e k : ℝ) : ℂ) := fun k =>
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hX k)
  have hDp : ContDiff ℝ ∞ fun e => ((D e a.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hD a.1)
  have hsl : ContDiff ℝ ∞ fun e => ((slideLength (X e) (D e) a.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_pi.1 hX _).sub
      (contDiff_const.mul (contDiff_pi.1 hD a.1))).sub (contDiff_pi.1 hX _))
  have hexp : ContDiff ℝ ∞ fun e => Complex.exp (turnAngle a.2 (3 * S e - 1) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_turnAngle a.2).comp
      ((contDiff_const.mul hS).sub contDiff_const))).mul contDiff_const).cexp
  have hT1 : ContDiff ℝ ∞ fun e => ((Real.smoothTransition (3 * S e) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul hS))
  have hT3 : ContDiff ℝ ∞ fun e => ((Real.smoothTransition (3 * S e - 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hS).sub contDiff_const))
  by_cases hk : k.val = a.1.val
  · have h : (fun e => letterMove (X e) (D e) a k (S e)) = fun e =>
        ((X e k : ℝ) : ℂ) + (Real.smoothTransition (3 * S e) : ℂ) *
          (slideLength (X e) (D e) a.1 : ℂ) + (D e a.1 : ℂ) *
            (1 - Complex.exp (turnAngle a.2 (3 * S e - 1) * Complex.I)) :=
      funext fun e => letterMove_left _ _ a hk _
    rw [h]
    exact ((hXk k).add (hT1.mul hsl)).add (hDp.mul (contDiff_const.sub hexp))
  · by_cases hk' : k.val = a.1.val + 1
    · have h : (fun e => letterMove (X e) (D e) a k (S e)) = fun e =>
          ((X e k : ℝ) : ℂ) - (D e a.1 : ℂ) *
            (1 - Complex.exp (turnAngle a.2 (3 * S e - 1) * Complex.I)) -
              (Real.smoothTransition (3 * S e - 2) : ℂ) * (slideLength (X e) (D e) a.1 : ℂ) :=
        funext fun e => letterMove_right _ _ a hk' _
      rw [h]
      exact ((hXk k).sub (hDp.mul (contDiff_const.sub hexp))).sub (hT3.mul hsl)
    · have h : (fun e => letterMove (X e) (D e) a k (S e)) = fun e => ((X e k : ℝ) : ℂ) :=
        funext fun e => letterMove_other _ _ a hk hk' _
      rw [h]
      exact hXk k

/-- During a letter at `p` with admissible parameters the two moving points have real parts
between `x p` and `x (p + 1)`. -/
theorem IsAdmissible.letterMove_re_mem (h : IsAdmissible x δ) (a : Fin (n - 1) × Bool)
    {k : Fin n} (hk : k.val = a.1.val ∨ k.val = a.1.val + 1) (s : ℝ) :
    x ⟨a.1.val, Nat.lt_of_lt_pred a.1.isLt⟩ ≤ (letterMove x δ a k s).re ∧
      (letterMove x δ a k s).re ≤ x ⟨a.1.val + 1, Nat.add_lt_of_lt_sub a.1.isLt⟩ := by
  have hl : a.1.val < n := Nat.lt_of_lt_pred a.1.isLt
  have hr : a.1.val + 1 < n := Nat.add_lt_of_lt_sub a.1.isLt
  have hsucc : x ⟨a.1.val + 1, hr⟩ = x ⟨a.1.val, hl⟩ + slideLength x δ a.1 + 2 * δ a.1 :=
    base_succ_eq_add_slideLength x δ a.1
  have hg := h.slide_pos a.1
  have hδ := h.pos a.1
  have hE := abs_le.1 (abs_re_exp_turnAngle_le a.2 (3 * s - 1))
  rcases hk with hk | hk
  · have h2 : x k = x ⟨a.1.val, hl⟩ := congrArg x (Fin.ext hk)
    have hT0 := Real.smoothTransition.nonneg (3 * s)
    have hT1 := Real.smoothTransition.le_one (3 * s)
    rw [letterMove_left x δ a hk, hsucc, h2]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
    constructor <;> nlinarith [hE.1, hE.2]
  · have h2 : x k = x ⟨a.1.val + 1, hr⟩ := congrArg x (Fin.ext hk)
    have hT0 := Real.smoothTransition.nonneg (3 * s - 2)
    have hT1 := Real.smoothTransition.le_one (3 * s - 2)
    rw [letterMove_right x δ a hk, h2, hsucc]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.one_re, zero_mul, sub_zero]
    constructor <;> nlinarith [hE.1, hE.2]

/-- The two moving points of a letter with admissible parameters are at distinct places at
every time. -/
theorem IsAdmissible.letterMove_left_ne_right (h : IsAdmissible x δ) (a : Fin (n - 1) × Bool)
    {k k' : Fin n} (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1) (s : ℝ) :
    letterMove x δ a k s ≠ letterMove x δ a k' s := by
  have hl : a.1.val < n := Nat.lt_of_lt_pred a.1.isLt
  have hr : a.1.val + 1 < n := Nat.add_lt_of_lt_sub a.1.isLt
  have hsucc : x ⟨a.1.val + 1, hr⟩ = x ⟨a.1.val, hl⟩ + slideLength x δ a.1 + 2 * δ a.1 :=
    base_succ_eq_add_slideLength x δ a.1
  have hg := h.slide_pos a.1
  have hδ := h.pos a.1
  have h2 : x k = x ⟨a.1.val, hl⟩ := congrArg x (Fin.ext hk)
  have h2' : x k' = x ⟨a.1.val + 1, hr⟩ := congrArg x (Fin.ext hk')
  rw [letterMove_left x δ a hk, letterMove_right x δ a hk', h2, h2', hsucc]
  intro heq
  rcases le_total s (1 / 3) with hs | hs
  · -- the first slide
    rw [exp_turnAngle_of_nonpos _ (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith : 3 * s - 2 ≤ 0)] at heq
    have hT1 := Real.smoothTransition.le_one (3 * s)
    have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, sub_self, mul_zero, add_zero, Complex.ofReal_zero] at hre
    nlinarith
  · rcases le_total s (2 / 3) with hs' | hs'
    · -- the half turn
      rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * s),
        Real.smoothTransition.zero_of_nonpos (by linarith : 3 * s - 2 ≤ 0)] at heq
      have h0 : (δ a.1 : ℂ) * Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I) = 0 := by
        push_cast at heq
        linear_combination (-1 / 2 : ℂ) * heq
      rcases mul_eq_zero.1 h0 with h3 | h3
      · exact hδ.ne' (by exact_mod_cast h3)
      · exact Complex.exp_ne_zero _ h3
    · -- the second slide
      rw [exp_turnAngle_of_one_le _ (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * s)] at heq
      have hT0 := Real.smoothTransition.nonneg (3 * s - 2)
      have hre := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.sub_re, Complex.one_re, sub_zero, Complex.neg_re, Complex.ofReal_one,
        Complex.one_im, mul_zero, one_mul, Complex.sub_im, Complex.neg_im, neg_zero] at hre
      nlinarith

/-- At every time of a letter with admissible parameters distinct points are at distinct
places. -/
theorem IsAdmissible.letterMove_injective (h : IsAdmissible x δ) (a : Fin (n - 1) × Bool)
    (s : ℝ) : Function.Injective fun k : Fin n => letterMove x δ a k s := by
  have hl : a.1.val < n := Nat.lt_of_lt_pred a.1.isLt
  have hr : a.1.val + 1 < n := Nat.add_lt_of_lt_sub a.1.isLt
  -- a point that does not move is not between the two places of the letter
  have hout : ∀ k : Fin n, k.val ≠ a.1.val → k.val ≠ a.1.val + 1 →
      x k < x ⟨a.1.val, hl⟩ ∨ x ⟨a.1.val + 1, hr⟩ < x k := by
    intro k h1 h2
    rcases Nat.lt_or_gt_of_ne h1 with h3 | h3
    · exact Or.inl (h.strictMono (Fin.lt_def.2 h3))
    · exact Or.inr (h.strictMono (Fin.lt_def.2 (by
        change a.1.val + 1 < k.val
        omega)))
  have hsep : ∀ k k' : Fin n, (k.val = a.1.val ∨ k.val = a.1.val + 1) → k'.val ≠ a.1.val →
      k'.val ≠ a.1.val + 1 → letterMove x δ a k s ≠ letterMove x δ a k' s := by
    intro k k' hk h1 h2 heq
    have hre := h.letterMove_re_mem a hk s
    rw [heq, letterMove_other x δ a h1 h2, Complex.ofReal_re] at hre
    rcases hout k' h1 h2 with h3 | h3
    · exact absurd hre.1 (not_le.2 h3)
    · exact absurd hre.2 (not_le.2 h3)
  intro k k' heq
  simp only at heq
  by_cases hk : k.val = a.1.val
  · by_cases hl' : k'.val = a.1.val
    · exact Fin.ext (hk.trans hl'.symm)
    · by_cases hr' : k'.val = a.1.val + 1
      · exact absurd heq (h.letterMove_left_ne_right a hk hr' s)
      · exact absurd heq (hsep k k' (Or.inl hk) hl' hr')
  · by_cases hk' : k.val = a.1.val + 1
    · by_cases hl' : k'.val = a.1.val
      · exact absurd heq.symm (h.letterMove_left_ne_right a hl' hk' s)
      · by_cases hr' : k'.val = a.1.val + 1
        · exact Fin.ext (hk'.trans hr'.symm)
        · exact absurd heq (hsep k k' (Or.inr hk') hl' hr')
    · by_cases hm : k'.val = a.1.val ∨ k'.val = a.1.val + 1
      · exact absurd heq.symm (hsep k' k hm hk hk')
      · push Not at hm
        rw [letterMove_other x δ a hk hk', letterMove_other x δ a hm.1 hm.2] at heq
        exact h.strictMono.injective (by exact_mod_cast heq)

/-! ### The strands of a word -/

/-- The strands of the empty word are constant. -/
@[simp]
theorem wordStrand_nil (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (k : Fin n) (t : ℝ) :
    wordStrand x δ [] k t = (x k : ℂ) :=
  rfl

/-- Down to depth `1` a strand follows the move of the first letter. -/
theorem wordStrand_cons_of_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ} (ht : t ≤ 1) :
    wordStrand x δ (a :: w) k t = letterMove x δ a k t := by
  rw [wordStrand, if_pos ht]

/-- Above the top a strand stays at its base point. -/
theorem wordStrand_of_nonpos (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ} (ht : t ≤ 0) :
    wordStrand x δ w k t = (x k : ℂ) := by
  cases w with
  | nil => rfl
  | cons a w =>
    rw [wordStrand_cons_of_le x δ a w k (ht.trans zero_le_one), letterMove_of_nonpos x δ a k ht]

/-- From depth `1` on a strand of the word `a :: w` is a strand of `w`, one unit lower, that
starts where the first letter has brought the point. -/
theorem wordStrand_cons_of_one_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    wordStrand x δ (a :: w) k t = wordStrand x δ w (BraidGroup.adjSwap n a.1 k) (t - 1) := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [wordStrand_cons_of_le x δ a w k le_rfl, letterMove_of_one_le x δ a k le_rfl,
      wordStrand_of_nonpos x δ w _ (by norm_num)]
  · rw [wordStrand, if_neg (not_le.2 ht')]

/-- A strand of `a :: w` is the sum of the move of `a` and of the displacement along a strand of
`w`, one unit lower. -/
theorem wordStrand_cons_eq_add (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (a : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (k : Fin n) (t : ℝ) :
    wordStrand x δ (a :: w) k t = letterMove x δ a k t +
      (wordStrand x δ w (BraidGroup.adjSwap n a.1 k) (t - 1) -
        (x (BraidGroup.adjSwap n a.1 k) : ℂ)) := by
  rcases le_total t 1 with ht | ht
  · rw [wordStrand_cons_of_le x δ a w k ht, wordStrand_of_nonpos x δ w _ (sub_nonpos.2 ht),
      sub_self, add_zero]
  · rw [wordStrand_cons_of_one_le x δ a w k ht, letterMove_of_one_le x δ a k ht]
    ring

/-- The strands of a word depend smoothly on the parameters and the depth together. -/
theorem contDiff_wordStrand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Fin n → ℝ} {D : E → Fin (n - 1) → ℝ} {S : E → ℝ} (hX : ContDiff ℝ ∞ X)
    (hD : ContDiff ℝ ∞ D) (hS : ContDiff ℝ ∞ S) (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    ContDiff ℝ ∞ fun e => wordStrand (X e) (D e) w k (S e) := by
  induction w generalizing k S with
  | nil => exact Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hX k)
  | cons a w ih =>
    have h : (fun e => wordStrand (X e) (D e) (a :: w) k (S e)) = fun e =>
        letterMove (X e) (D e) a k (S e) +
          (wordStrand (X e) (D e) w (BraidGroup.adjSwap n a.1 k) (S e - 1) -
            (X e (BraidGroup.adjSwap n a.1 k) : ℂ)) :=
      funext fun e => wordStrand_cons_eq_add _ _ a w k _
    rw [h]
    exact (contDiff_letterMove hX hD hS a k).add
      ((ih (hS.sub contDiff_const) _).sub (Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 hX _)))

/-- Below the bottom a strand stays at its end point, the base point of the image of its
starting place under the permutation of the strands of the word. -/
theorem wordStrand_of_length_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (w : List (Fin (n - 1) × Bool)) (k : Fin n) {t : ℝ} (ht : (w.length : ℝ) ≤ t) :
    wordStrand x δ w k t = (x (strandPerm w k) : ℂ) := by
  induction w generalizing k t with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons] at ht
    push_cast at ht
    have h1 : (1 : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) w.length]
    rw [wordStrand_cons_of_one_le x δ a w k h1, ih _ (by linarith), strandPerm_cons,
      Equiv.Perm.mul_apply]

/-- At every depth distinct strands are at distinct points: the strands of a word with
admissible parameters never meet. -/
theorem IsAdmissible.wordStrand_injective (h : IsAdmissible x δ)
    (w : List (Fin (n - 1) × Bool)) (t : ℝ) :
    Function.Injective fun k : Fin n => wordStrand x δ w k t := by
  induction w generalizing t with
  | nil =>
    intro k k' heq
    simp only [wordStrand_nil] at heq
    exact h.strictMono.injective (by exact_mod_cast heq)
  | cons a w ih =>
    intro k k' heq
    simp only at heq
    rcases le_or_gt t 1 with ht | ht
    · rw [wordStrand_cons_of_le x δ a w k ht, wordStrand_cons_of_le x δ a w k' ht] at heq
      exact h.letterMove_injective a t heq
    · rw [wordStrand_cons_of_one_le x δ a w k ht.le,
        wordStrand_cons_of_one_le x δ a w k' ht.le] at heq
      exact (BraidGroup.adjSwap n a.1).injective (ih (t - 1) heq)

/-- **The window of a letter.** Between the depths `i` and `i + 1` a strand of the word `w`
follows the move of the letter number `i` of `w`, from the place to which the first `i` letters
have brought it. -/
theorem wordStrand_eq_letterMove (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (w : List (Fin (n - 1) × Bool)) (k : Fin n) {i : ℕ} (hi : i < w.length) {t : ℝ}
    (h0 : (i : ℝ) ≤ t) (h1 : t ≤ i + 1) :
    wordStrand x δ w k t = letterMove x δ w[i] (strandPerm (w.take i) k) (t - i) := by
  induction w generalizing k i t with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a w ih =>
    cases i with
    | zero =>
      simp only [Nat.cast_zero, zero_add] at h1
      rw [wordStrand_cons_of_le x δ a w k h1]
      simp
    | succ i =>
      push_cast at h0 h1
      have hi' : i < w.length := by simpa using hi
      rw [wordStrand_cons_of_one_le x δ a w k (by linarith [Nat.cast_nonneg (α := ℝ) i]),
        ih _ hi' (by linarith) (by linarith)]
      simp only [List.getElem_cons_succ, List.take_succ_cons, strandPerm_cons,
        Equiv.Perm.mul_apply]
      congr 1
      push_cast
      ring

/-! ### The path between the heights `-1` and `1` -/

/-- Below the height `-1` a strand of the path is at its base point. -/
theorem wordPath_of_le_neg_one (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (w : List (Fin (n - 1) × Bool)) (j : Fin n) {t : ℝ} (ht : t ≤ -1) :
    wordPath x δ w j t = (x j : ℂ) := by
  have h1 : (w.length : ℝ) ≤ (1 - t) * w.length / 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) w.length]
  rw [wordPath, wordStrand_of_length_le x δ w _ h1, strandPerm_eq_toPerm_inv,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- Above the height `1` the strand from the bottom place `j` is at the base point of the place
that the permutation of the braid of the word assigns to `j`. -/
theorem wordPath_of_one_le (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (w : List (Fin (n - 1) × Bool)) (j : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    wordPath x δ w j t =
      (x (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)) j) : ℂ) := by
  have h1 : (1 - t) * w.length / 2 ≤ 0 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) w.length]
  rw [wordPath, wordStrand_of_nonpos x δ w _ h1]

/-- At every height distinct strands of the path of a word with admissible parameters are at
distinct points. -/
theorem IsAdmissible.wordPath_injective (h : IsAdmissible x δ) (w : List (Fin (n - 1) × Bool))
    (t : ℝ) : Function.Injective fun j : Fin n => wordPath x δ w j t := fun _ _ heq =>
  (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))).injective
    (h.wordStrand_injective w _ heq)

/-- The path of a word depends smoothly on the parameters and the height together. -/
theorem contDiff_wordPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Fin n → ℝ} {D : E → Fin (n - 1) → ℝ} {S : E → ℝ} (hX : ContDiff ℝ ∞ X)
    (hD : ContDiff ℝ ∞ D) (hS : ContDiff ℝ ∞ S) (w : List (Fin (n - 1) × Bool)) (j : Fin n) :
    ContDiff ℝ ∞ fun e => wordPath (X e) (D e) w j (S e) :=
  contDiff_wordStrand hX hD
    (((contDiff_const.sub hS).mul contDiff_const).div_const 2) w _

/-! ### Convexity of the admissible parameters -/

end Kontsevich.Plat
