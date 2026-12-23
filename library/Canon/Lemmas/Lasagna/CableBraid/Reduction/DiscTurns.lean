/-
Turns of two neighbouring points on a line, in the plane and in the disc.
-/
import Canon.Lasagna.Cable
import Mathlib.Analysis.Complex.Basic

/-!
# Turns of neighbours

Two neighbouring points `x a < x b` of a line turn about their midpoint, `z` being the place on
the unit circle that the turn has reached, and the other points rest.  A map of the plane onto the
disc that keeps the upper half, the line and the lower half, interpolated linearly with any other
such motion, never lets two points meet.  Also here: such a map, which carries the half integers
to the places `± copyRadius j` of the parallels.

## Main definitions and results

* `Lasagna.exchangePoint`: the turn.
* `Lasagna.injective_of_im`: one point above the line, one below, the others on it.
* `Lasagna.injective_exchangePoint_interpolation`: the interpolated turns.
* `Lasagna.discPlace`, `Lasagna.discUnplace`: the map and its inverse.
-/

open Complex Function Set

noncomputable section

namespace Lasagna

variable {ι : Type*} [DecidableEq ι]

/-- The pair `a`, `b` turned about its midpoint up to the place `z` of the circle. -/
def exchangePoint (x : ι → ℝ) (a b : ι) (z : ℂ) (c : ι) : ℂ :=
  if c = a then ((x a + x b) / 2 : ℝ) - z * ((x b - x a) / 2 : ℝ)
  else if c = b then ((x a + x b) / 2 : ℝ) + z * ((x b - x a) / 2 : ℝ)
  else x c

theorem exchangePoint_left (x : ι → ℝ) (a b : ι) (z : ℂ) :
    exchangePoint x a b z a = ((x a + x b) / 2 : ℝ) - z * ((x b - x a) / 2 : ℝ) :=
  if_pos rfl

theorem exchangePoint_right (x : ι → ℝ) {a b : ι} (hab : a ≠ b) (z : ℂ) :
    exchangePoint x a b z b = ((x a + x b) / 2 : ℝ) + z * ((x b - x a) / 2 : ℝ) := by
  rw [exchangePoint, if_neg hab.symm, if_pos rfl]

theorem exchangePoint_of_ne (x : ι → ℝ) {a b c : ι} (ha : c ≠ a) (hb : c ≠ b) (z : ℂ) :
    exchangePoint x a b z c = x c := by
  rw [exchangePoint, if_neg ha, if_neg hb]

theorem exchangePoint_one (x : ι → ℝ) (a b : ι) :
    exchangePoint x a b 1 = fun c => (x c : ℂ) := funext fun c => by
  unfold exchangePoint
  split_ifs with ha hb
  · subst ha; push_cast; ring
  · subst hb; push_cast; ring
  · rfl

theorem exchangePoint_neg (x : ι → ℝ) (a b : ι) (z : ℂ) (c : ι) :
    exchangePoint x a b (-z) c = exchangePoint x a b z (Equiv.swap a b c) := by
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne c a with rfl | hc <;> simp [exchangePoint, *]
  rcases eq_or_ne c a with rfl | ha
  · rw [Equiv.swap_apply_left, exchangePoint_left, exchangePoint_right x hab]
    ring
  rcases eq_or_ne c b with rfl | hb
  · rw [Equiv.swap_apply_right, exchangePoint_left, exchangePoint_right x hab]
    ring
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, exchangePoint_of_ne x ha hb, exchangePoint_of_ne x ha hb]

theorem exchangePoint_neg_one (x : ι → ℝ) (a b : ι) :
    exchangePoint x a b (-1) = fun c => (x (Equiv.swap a b c) : ℂ) :=
  funext fun c => by rw [exchangePoint_neg, exchangePoint_one]

theorem norm_exchangePoint_lt_one {x : ι → ℝ} (hx : ∀ c, |x c| < 1) (a b : ι) {z : ℂ}
    (hz : ‖z‖ = 1) (c : ι) : ‖exchangePoint x a b z c‖ < 1 := by
  have key : |(x a + x b) / 2| + |(x b - x a) / 2| < 1 := by
    have ha := abs_lt.1 (hx a)
    have hb := abs_lt.1 (hx b)
    rcases abs_cases ((x a + x b) / 2) with h | h <;>
      rcases abs_cases ((x b - x a) / 2) with h' | h' <;> linarith
  unfold exchangePoint
  split_ifs
  · refine (norm_sub_le _ _).trans_lt ?_
    rwa [norm_mul, hz, one_mul, Complex.norm_real, Complex.norm_real]
  · refine (norm_add_le _ _).trans_lt ?_
    rwa [norm_mul, hz, one_mul, Complex.norm_real, Complex.norm_real]
  · rw [Complex.norm_real]
    exact hx c

omit [DecidableEq ι] in
/-- One point above the line, one below and different points on it are different. -/
theorem injective_of_im {x : ι → ℝ} (hx : Injective x) {w : ι → ℂ} {a b : ι}
    (hw : ∀ c, c ≠ a → c ≠ b → w c = x c) (hab : (w a).im * (w b).im < 0) : Injective w := by
  have hna : (w a).im ≠ 0 := fun e => by simp [e] at hab
  have hnb : (w b).im ≠ 0 := fun e => by simp [e] at hab
  have hne : w a ≠ w b := fun e => by
    rw [e] at hab
    exact (mul_self_nonneg _).not_gt hab
  have hcases : ∀ c, (c = a ∨ c = b) ∨ w c = x c := fun c => by
    rcases eq_or_ne c a with ha | ha
    · exact Or.inl (Or.inl ha)
    rcases eq_or_ne c b with hb | hb
    exacts [Or.inl (Or.inr hb), Or.inr (hw c ha hb)]
  intro c d h
  rcases hcases c with (rfl | rfl) | hc <;> rcases hcases d with (rfl | rfl) | hd
  all_goals first
    | rfl
    | exact absurd h hne
    | exact absurd h.symm hne
    | exact absurd (by rw [h, hd, Complex.ofReal_im]) hna
    | exact absurd (by rw [h, hd, Complex.ofReal_im]) hnb
    | exact absurd (by rw [← h, hc, Complex.ofReal_im]) hna
    | exact absurd (by rw [← h, hc, Complex.ofReal_im]) hnb
    | exact hx (Complex.ofReal_injective (hc.symm.trans (h.trans hd)))

theorem im_exchangePoint_left (x : ι → ℝ) (a b : ι) (z : ℂ) :
    (exchangePoint x a b z a).im = -(z.im * ((x b - x a) / 2)) := by
  rw [exchangePoint_left, Complex.sub_im, Complex.ofReal_im, Complex.im_mul_ofReal, zero_sub]

theorem im_exchangePoint_right (x : ι → ℝ) {a b : ι} (hab : a ≠ b) (z : ℂ) :
    (exchangePoint x a b z b).im = z.im * ((x b - x a) / 2) := by
  rw [exchangePoint_right x hab, Complex.add_im, Complex.ofReal_im, Complex.im_mul_ofReal,
    zero_add]

omit [DecidableEq ι] in
theorem eq_one_or_eq_neg_one_of_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (h : z.im = 0) :
    z = 1 ∨ z = -1 := by
  have h1 := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, h] at h1
  have h2 : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with e | e
  · exact Or.inl (Complex.ext (by simp; linarith) (by simp [h]))
  · exact Or.inr (Complex.ext (by simp; linarith) (by simp [h]))

/-- **Interpolated turns.**  Let `f` keep the two half planes and carry the places `x` of a line
to places `y`, different from each other, where the order of `a` and `b` is the same.  Between
the turn of `x` moved by `f` and the turn of `y` no two points meet. -/
theorem injective_exchangePoint_interpolation {x y : ι → ℝ} (hy : Injective y) {a b : ι}
    (hxab : x a < x b) (hyab : y a < y b) {f : ℂ → ℂ} (hf : ∀ c, f (x c) = y c)
    (him : ∀ w : ℂ, w.im ≠ 0 → 0 < (f w).im / w.im) {z : ℂ} (hz : ‖z‖ = 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective fun c => (1 - s) • f (exchangePoint x a b z c) + s • exchangePoint y a b z c := by
  have hab : a ≠ b := fun e => hxab.ne (congrArg x e)
  have e0 : ∀ w : ℂ, (1 - s) • w + s • w = w := fun w => by rw [← add_smul]; simp
  by_cases h : z.im = 0
  · rcases eq_one_or_eq_neg_one_of_im_eq_zero hz h with rfl | rfl
    · simp only [exchangePoint_one, hf, e0]
      exact Complex.ofReal_injective.comp hy
    · simp only [exchangePoint_neg_one, hf, e0]
      exact (Complex.ofReal_injective.comp hy).comp (Equiv.injective _)
  refine injective_of_im hy (a := a) (b := b) (fun c ha hb => ?_) ?_
  · simp only [exchangePoint_of_ne _ ha hb, hf, e0]
  · have hx' : 0 < (x b - x a) / 2 := by linarith
    have hy' : 0 < (y b - y a) / 2 := by linarith
    have h1 := him (exchangePoint x a b z a) (by
      rw [im_exchangePoint_left]; exact neg_ne_zero.2 (mul_ne_zero h hx'.ne'))
    have h2 := him (exchangePoint x a b z b) (by
      rw [im_exchangePoint_right x hab]; exact mul_ne_zero h hx'.ne')
    rw [im_exchangePoint_left] at h1
    rw [im_exchangePoint_right x hab] at h2
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, im_exchangePoint_left,
      im_exchangePoint_right y hab]
    set A := (f (exchangePoint x a b z a)).im
    set B := (f (exchangePoint x a b z b)).im
    set u := (y b - y a) / 2
    set v := (x b - x a) / 2
    have hA : A = -(z.im * v) * (A / -(z.im * v)) := by field_simp
    have hB : B = z.im * v * (B / (z.im * v)) := by field_simp
    have hpos : ∀ r : ℝ, 0 < r → 0 < (1 - s) * (v * r) + s * u := fun r hr => by
      rcases eq_or_lt_of_le hs.1 with e | e
      · rw [← e]; simpa using mul_pos hx' hr
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hx'.le hr.le), mul_pos e hy']
    have := mul_pos (mul_pos (hpos _ h1) (hpos _ h2)) (mul_self_pos.2 h)
    calc ((1 - s) * A + s * -(z.im * u)) * ((1 - s) * B + s * (z.im * u))
        = -(((1 - s) * (v * (A / -(z.im * v))) + s * u) *
            ((1 - s) * (v * (B / (z.im * v))) + s * u) * (z.im * z.im)) := by
          conv_lhs => rw [hA, hB]
          ring
      _ < 0 := by linarith

/-- The pair never meets another point. -/
theorem injective_exchangePoint {x : ι → ℝ} (hx : Injective x) {a b : ι} (hab : x a < x b) {z : ℂ}
    (hz : ‖z‖ = 1) : Injective (exchangePoint x a b z) := by
  simpa using injective_exchangePoint_interpolation hx hab hab (f := id) (fun _ => rfl)
    (fun w hw => by simp [hw]) hz (s := 1) ⟨zero_le_one, le_rfl⟩

/-! ### The plane as the disc -/

/-- The real part moved away from `0` by up to `1 / 2`. -/
def spreadReal (z : ℂ) : ℂ := z + ((max (-(1 / 2)) (min z.re (1 / 2)) : ℝ) : ℂ)

/-- The inverse of `Lasagna.spreadReal`. -/
def gatherReal (z : ℂ) : ℂ := z - ((max (-1) (min z.re 1) / 2 : ℝ) : ℂ)

theorem gatherReal_spreadReal (z : ℂ) : gatherReal (spreadReal z) = z := by
  unfold gatherReal spreadReal
  rw [add_sub_assoc, ← Complex.ofReal_sub, Complex.add_re, Complex.ofReal_re, add_eq_left,
    Complex.ofReal_eq_zero]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem spreadReal_gatherReal (z : ℂ) : spreadReal (gatherReal z) = z := by
  unfold gatherReal spreadReal
  rw [sub_add, ← Complex.ofReal_sub, Complex.sub_re, Complex.ofReal_re, sub_eq_self,
    Complex.ofReal_eq_zero]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem continuous_spreadReal : Continuous spreadReal :=
  continuous_id.add (Complex.continuous_ofReal.comp
    (continuous_const.max (Complex.continuous_re.min continuous_const)))

theorem continuous_gatherReal : Continuous gatherReal :=
  continuous_id.sub (Complex.continuous_ofReal.comp
    ((continuous_const.max (Complex.continuous_re.min continuous_const)).div_const 2))

/-- The plane as the disc, the integers `q`, `q + 1`, … and `q - 1`, `q - 2`, … at the places of
the parallels after a shift by `1`. -/
def discPlace (q : ℕ) (z : ℂ) : ℂ :=
  (1 + ‖spreadReal (z - ((q : ℂ) + 1 / 2))‖)⁻¹ • spreadReal (z - ((q : ℂ) + 1 / 2))

/-- The inverse of `Lasagna.discPlace` on the disc. -/
def discUnplace (q : ℕ) (w : ℂ) : ℂ := gatherReal ((1 - ‖w‖)⁻¹ • w) + ((q : ℂ) + 1 / 2)

theorem norm_discPlace_lt_one (q : ℕ) (z : ℂ) : ‖discPlace q z‖ < 1 := by
  rw [discPlace, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
    div_lt_one (by positivity)]
  linarith

theorem continuous_discPlace (q : ℕ) : Continuous (discPlace q) := by
  have h : Continuous fun z : ℂ => spreadReal (z - ((q : ℂ) + 1 / 2)) :=
    continuous_spreadReal.comp (continuous_id.sub continuous_const)
  exact ((continuous_const.add h.norm).inv₀ fun z => (by positivity :
    (1 : ℝ) + ‖spreadReal (z - ((q : ℂ) + 1 / 2))‖ ≠ 0)).smul h

theorem continuousOn_discUnplace (q : ℕ) : ContinuousOn (discUnplace q) {w | ‖w‖ < 1} := by
  have h : ContinuousOn (fun w : ℂ => (1 - ‖w‖)⁻¹ • w) {w | ‖w‖ < 1} :=
    ((continuousOn_const.sub continuous_norm.continuousOn).inv₀ fun w hw =>
      (sub_pos.2 (show ‖w‖ < 1 from hw)).ne').smul continuousOn_id
  exact (continuous_gatherReal.comp_continuousOn h).add continuousOn_const

theorem discUnplace_discPlace (q : ℕ) (z : ℂ) : discUnplace q (discPlace q z) = z := by
  set u := spreadReal (z - ((q : ℂ) + 1 / 2)) with hu
  have hp : (0 : ℝ) < 1 + ‖u‖ := by positivity
  have e : (1 - ‖discPlace q z‖)⁻¹ • discPlace q z = u := by
    rw [discPlace, ← hu, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [show (1 - (1 + ‖u‖)⁻¹ * ‖u‖)⁻¹ * (1 + ‖u‖)⁻¹ = (1 : ℝ) by field_simp; ring, one_smul]
  rw [discUnplace, e, hu, gatherReal_spreadReal, sub_add_cancel]

theorem discPlace_discUnplace (q : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    discPlace q (discUnplace q w) = w := by
  have hp : (0 : ℝ) < 1 - ‖w‖ := sub_pos.2 hw
  rw [discPlace, discUnplace, add_sub_cancel_right, spreadReal_gatherReal, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hp.le), smul_smul]
  rw [show (1 + (1 - ‖w‖)⁻¹ * ‖w‖)⁻¹ * (1 - ‖w‖)⁻¹ = (1 : ℝ) by field_simp; ring, one_smul]

theorem injective_discPlace (q : ℕ) : Injective (discPlace q) :=
  LeftInverse.injective (discUnplace_discPlace q)

/-- The upper and the lower half planes are kept. -/
theorem im_discPlace_div_im (q : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    0 < (discPlace q z).im / z.im := by
  have e : (spreadReal (z - ((q : ℂ) + 1 / 2))).im = z.im := by simp [spreadReal]
  rw [discPlace, Complex.smul_im, e, smul_eq_mul, mul_div_assoc, div_self hz, mul_one]
  exact inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))

/-- The places of the parallels directed like the component. -/
theorem discPlace_add (q j : ℕ) : discPlace q ((q + j : ℕ) + 1) = (copyRadius j : ℂ) := by
  have e : spreadReal (((q + j : ℕ) : ℂ) + 1 - ((q : ℂ) + 1 / 2)) = (((j : ℝ) + 1 : ℝ) : ℂ) := by
    have hj : (0 : ℝ) ≤ j := by positivity
    rw [show ((q + j : ℕ) : ℂ) + 1 - ((q : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) by
      push_cast; ring, spreadReal, Complex.ofReal_re, min_eq_right (by linarith),
      max_eq_right (by norm_num)]
    push_cast; ring
  rw [discPlace, e, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.real_smul,
    ← Complex.ofReal_mul, copyRadius]
  congr 1
  field_simp
  ring

/-- The places of the parallels directed against the component. -/
theorem discPlace_sub {q j : ℕ} (hj : j < q) :
    discPlace q ((q - 1 - j : ℕ) + 1) = -(copyRadius j : ℂ) := by
  have e : spreadReal (((q - 1 - j : ℕ) : ℂ) + 1 - ((q : ℂ) + 1 / 2)) =
      ((-((j : ℝ) + 1) : ℝ) : ℂ) := by
    have hj' : (0 : ℝ) ≤ j := by positivity
    rw [show ((q - 1 - j : ℕ) : ℂ) + 1 - ((q : ℂ) + 1 / 2) = ((-((j : ℝ) + 1 / 2) : ℝ) : ℂ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring, spreadReal,
      Complex.ofReal_re, min_eq_left (by linarith), max_eq_left (by linarith)]
    push_cast; ring
  rw [discPlace, e, Complex.norm_real,
    Real.norm_of_nonpos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]),
    Complex.real_smul, ← Complex.ofReal_mul, copyRadius, ← Complex.ofReal_neg]
  congr 1
  field_simp
  ring

end Lasagna

end
