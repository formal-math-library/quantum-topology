/-
The projection of the Whitehead clasp with a tilted meridian.
-/
import Canon.Lemmas.Diagram.LinkSlotMarking
import Canon.Lemmas.Knot.WhiteheadLink.Code

/-!
# The projection of the Whitehead clasp with a meridian

The Whitehead clasp and a tilted meridian of the solid torus are laid in a thin tube around the
round circle of the plane.  Their vertical projection crosses itself in six points: two of the clasp
and four on the meridian, which passes over the two strands of the clasp and returns below them.

## Main definitions and results

* `Knot.WhiteheadLink.abscissa`, `Knot.WhiteheadLink.ordinate`, `Knot.WhiteheadLink.rise`: the
  coordinates of the two curves.
* `Knot.WhiteheadLink.isDiagramOf_code`: the projection has the code `Knot.WhiteheadLink.code`.
-/

open scoped Manifold ContDiff
open Real Diagram

noncomputable section

namespace Knot.WhiteheadLink

/-- The position along the solid torus, as a part of three quarters of a turn: the tilted meridian
is the component `0`, the clasp the component `1`. -/
def abscissa (i : Fin 2) (s : ℝ) : ℝ := (![45 / 164, 1] : Fin 2 → ℝ) i * sin s

/-- The level of the two curves, from the inner side of the annulus to the outer one. -/
def ordinate (i : Fin 2) (s : ℝ) : ℝ := (![200 / 123, 1] : Fin 2 → ℝ) i * cos s

/-- The height of the two curves. -/
def rise (b : Bool) (i : Fin 2) (s : ℝ) : ℝ :=
  (![50 / 123 * sin s, (if b then 1 else -1) * sin (2 * s) / 4] : Fin 2 → ℝ) i

/-! ### The listed points -/

/-- The component of the listed points. -/
def side : Fin 12 → Fin 2 := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The parameters of the listed points. -/
def par : Fin 12 → ℝ :=
  ![-arcsin (4 / 5), arcsin (4 / 5), π - arcsin (4 / 5), π + arcsin (4 / 5), -arcsin (2 / 3),
    -arcsin (9 / 41), arcsin (9 / 41), arcsin (2 / 3), π - arcsin (2 / 3), π - arcsin (9 / 41),
    π + arcsin (9 / 41), π + arcsin (2 / 3)]

/-- The listed point with the same shadow. -/
def mate : Fin 12 → Fin 12 := ![5, 6, 9, 10, 7, 0, 1, 4, 11, 2, 3, 8]

/-- Whether a listed point is the higher one. -/
def isHigh (b : Bool) : Fin 12 → Bool :=
  ![false, true, true, false, !b, true, false, b, !b, false, true, b]

/-- Whether the crossing at a listed point is positive. -/
def isPositive (b : Bool) : Fin 12 → Bool :=
  ![true, true, false, false, b, true, true, b, b, false, false, b]

/-- The listed point of a dart. -/
def slot (b : Bool) (d : (code b).Dart) : Fin 12 :=
  if d.2 = 0 ∨ d.2 = 2 then (![7, 8, 1, 2, 3, 0] : Fin 6 → Fin 12) d.1
  else (![4, 11, 6, 9, 10, 5] : Fin 6 → Fin 12) d.1

/-- The sines at the listed points. -/
def sines : Fin 12 → ℝ :=
  ![-(4 / 5), 4 / 5, 4 / 5, -(4 / 5), -(2 / 3), -(9 / 41), 9 / 41, 2 / 3, 2 / 3, 9 / 41, -(9 / 41),
    -(2 / 3)]

/-- The cosines at the listed points. -/
def cosines : Fin 12 → ℝ :=
  ![3 / 5, 3 / 5, -(3 / 5), -(3 / 5), √5 / 3, 40 / 41, 40 / 41, √5 / 3, -(√5 / 3), -(40 / 41),
    -(40 / 41), -(√5 / 3)]

/-- The sines and cosines at the listed points. -/
theorem sin_cos_par (a : Fin 12) : sin (par a) = sines a ∧ cos (par a) = cosines a := by
  have h1 : sin (arcsin (4 / 5)) = 4 / 5 := sin_arcsin (by norm_num) (by norm_num)
  have h2 : sin (arcsin (2 / 3)) = 2 / 3 := sin_arcsin (by norm_num) (by norm_num)
  have h3 : sin (arcsin (9 / 41)) = 9 / 41 := sin_arcsin (by norm_num) (by norm_num)
  have c1 : cos (arcsin (4 / 5)) = 3 / 5 := by
    rw [cos_arcsin, sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have c2 : cos (arcsin (2 / 3)) = √5 / 3 := by
    rw [cos_arcsin, sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity), div_mul_div_comm,
      mul_self_sqrt (by norm_num)]; norm_num
  have c3 : cos (arcsin (9 / 41)) = 40 / 41 := by
    rw [cos_arcsin, sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  fin_cases a <;>
    simp [par, sines, cosines, h1, h2, h3, c1, c2, c3, sin_add, cos_add, sin_pi_sub, cos_pi_sub]

/-- The parameters of the listed points increase along each component. -/
theorem par_lt {a b : Fin 12} (h : side a = side b) (hab : a < b) : par a < par b := by
  have h1 : 0 < arcsin (9 / 41) := arcsin_pos.2 (by norm_num)
  have h2 : arcsin (9 / 41) < arcsin (2 / 3) :=
    strictMonoOn_arcsin (by norm_num) (by norm_num) (by norm_num)
  have h3 : arcsin (2 / 3) < arcsin (4 / 5) :=
    strictMonoOn_arcsin (by norm_num) (by norm_num) (by norm_num)
  have h4 : arcsin (4 / 5) < π / 2 := arcsin_lt_pi_div_two.2 (by norm_num)
  have hm : StrictMono fun a => par a + (side a : ℕ) * (4 * π) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [par, side] <;> linarith
  have := hm hab
  simp only [h] at this
  linarith

/-- The parameters of the listed points lie within one period. -/
theorem par_sub_par_lt (a b : Fin 12) : par a - par b < 2 * π := by
  have h : ∀ a, -(π / 2) < par a ∧ par a < 3 * π / 2 := fun a => by
    have h1 : 0 < arcsin (9 / 41) := arcsin_pos.2 (by norm_num)
    have h2 : arcsin (9 / 41) < arcsin (2 / 3) :=
      strictMonoOn_arcsin (by norm_num) (by norm_num) (by norm_num)
    have h3 : arcsin (2 / 3) < arcsin (4 / 5) :=
      strictMonoOn_arcsin (by norm_num) (by norm_num) (by norm_num)
    have h4 : arcsin (4 / 5) < π / 2 := arcsin_lt_pi_div_two.2 (by norm_num)
    fin_cases a <;> simp [par] <;> constructor <;> linarith
  linarith [(h a).2, (h b).1]

/-! ### The double points -/

/-- Two points of the annulus agree exactly if they have the same level and their positions differ
by full turns. -/
theorem exists_int_of_polar_eq {ε X Y X' Y' : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (hY : |Y| < 2)
    (hY' : |Y'| < 2)
    (hx : (1 - ε * (1 / 2 + Y / 4)) * cos (3 * π / 2 * X) =
      (1 - ε * (1 / 2 + Y' / 4)) * cos (3 * π / 2 * X'))
    (hy : (1 - ε * (1 / 2 + Y / 4)) * sin (3 * π / 2 * X) =
      (1 - ε * (1 / 2 + Y' / 4)) * sin (3 * π / 2 * X')) :
    Y = Y' ∧ ∃ n : ℤ, 3 * (X - X') = 4 * n := by
  have hR : 0 < 1 - ε * (1 / 2 + Y / 4) := by nlinarith [abs_lt.1 hY]
  have hR' : 0 < 1 - ε * (1 / 2 + Y' / 4) := by nlinarith [abs_lt.1 hY']
  have hsq : (1 - ε * (1 / 2 + Y / 4)) ^ 2 = (1 - ε * (1 / 2 + Y' / 4)) ^ 2 := by
    have e1 := sin_sq_add_cos_sq (3 * π / 2 * X)
    have e2 := sin_sq_add_cos_sq (3 * π / 2 * X')
    have e3 := congrArg (· ^ 2) hx
    have e4 := congrArg (· ^ 2) hy
    simp only [mul_pow] at e3 e4
    linear_combination e3 + e4 - (1 - ε * (1 / 2 + Y / 4)) ^ 2 * e1 +
      (1 - ε * (1 / 2 + Y' / 4)) ^ 2 * e2
  have hRR : 1 - ε * (1 / 2 + Y / 4) = 1 - ε * (1 / 2 + Y' / 4) :=
    (pow_left_inj₀ hR.le hR'.le two_ne_zero).1 hsq
  rw [hRR] at hx hy
  obtain ⟨n, hn⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hR'.ne' hx)
    (mul_left_cancel₀ hR'.ne' hy)
  refine ⟨?_, n, ?_⟩
  · have : ε * (Y - Y') = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left h0.ne']
  · have : π * (3 * (X - X') - 4 * n) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left pi_ne_zero]

/-- The level of a point of either curve. -/
theorem abs_ordinate_lt (i : Fin 2) (s : ℝ) : |ordinate i s| < 2 := by
  have := abs_cos_le_one s
  fin_cases i
  · simp only [ordinate, abs_mul]
    norm_num
    linarith
  · simp only [ordinate, abs_mul]
    norm_num
    linarith

/-- The clasp meets itself over the point opposite to the meridian. -/
theorem exists_self_meeting {s t : ℝ} (hc : cos s = cos t) {n : ℤ}
    (hn : 3 * (sin s - sin t) = 4 * n) (hne : ¬ (sin s = sin t ∧ cos s = cos t)) :
    ∃ a, side a = 1 ∧ side (mate a) = 1 ∧ (sin s = sines a ∧ cos s = cosines a) ∧
      sin t = sines (mate a) ∧ cos t = cosines (mate a) := by
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have hst : sin s = -sin t := by
    have : sin s ^ 2 = sin t ^ 2 := by rw [hc] at hs; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 this).resolve_left fun h => hne ⟨h, hc⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne ⟨by simpa [sub_eq_zero] using hn, hc⟩
  have hn1 : n = 1 ∨ n = -1 := by
    have h1 : (n : ℝ) < 2 := by linarith [sin_le_one s, neg_one_le_sin t]
    have h2 : (-2 : ℝ) < n := by linarith [neg_one_le_sin s, sin_le_one t]
    have h1' : n < 2 := by exact_mod_cast h1
    have h2' : -2 < n := by exact_mod_cast h2
    omega
  have h5 : cos t = √5 / 3 ∨ cos t = -(√5 / 3) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [div_pow, sq_sqrt (by norm_num)]
    rcases hn1 with rfl | rfl
    · have : sin t = -(2 / 3) := by push_cast at hn; linarith
      rw [this] at ht; linarith
    · have : sin t = 2 / 3 := by push_cast at hn; linarith
      rw [this] at ht; linarith
  rcases hn1 with rfl | rfl
  · have e : sin t = -(2 / 3) := by push_cast at hn; linarith
    rcases h5 with h5 | h5
    · exact ⟨7, rfl, rfl, ⟨by rw [hst, e]; simp [sines], hc.trans h5⟩, e, h5⟩
    · exact ⟨8, rfl, rfl, ⟨by rw [hst, e]; simp [sines], hc.trans h5⟩, e, h5⟩
  · have e : sin t = 2 / 3 := by push_cast at hn; linarith
    rcases h5 with h5 | h5
    · exact ⟨4, rfl, rfl, ⟨by rw [hst, e]; simp [sines], hc.trans h5⟩, e, h5⟩
    · exact ⟨11, rfl, rfl, ⟨by rw [hst, e]; simp [sines], hc.trans h5⟩, e, h5⟩

/-- The tilted meridian meets the clasp in four points. -/
theorem exists_meeting {s t : ℝ} (hc : 200 / 123 * cos s = cos t) {n : ℤ}
    (hn : 3 * (45 / 164 * sin s - sin t) = 4 * n) :
    ∃ a, side a = 0 ∧ side (mate a) = 1 ∧ (sin s = sines a ∧ cos s = cosines a) ∧
      sin t = sines (mate a) ∧ cos t = cosines (mate a) := by
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) < 1 := by linarith [sin_le_one s, neg_one_le_sin t]
    have h2 : (-1 : ℝ) < n := by linarith [neg_one_le_sin s, sin_le_one t]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  have e : sin t = 45 / 164 * sin s := by rw [hn0] at hn; push_cast at hn; linarith
  have hcos : cos s = 3 / 5 ∨ cos s = -(3 / 5) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [e, ← hc] at ht
    nlinarith
  have hsin : sin s = 4 / 5 ∨ sin s = -(4 / 5) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rcases hcos with h | h <;> rw [h] at hs <;> linarith
  rcases hcos with hcos | hcos <;> rcases hsin with hsin | hsin
  · exact ⟨1, rfl, rfl, ⟨hsin, hcos⟩, (by rw [e, hsin]; norm_num : sin t = 9 / 41),
      (by rw [← hc, hcos]; norm_num : cos t = 40 / 41)⟩
  · exact ⟨0, rfl, rfl, ⟨hsin, hcos⟩, (by rw [e, hsin]; norm_num : sin t = -(9 / 41)),
      (by rw [← hc, hcos]; norm_num : cos t = 40 / 41)⟩
  · exact ⟨2, rfl, rfl, ⟨hsin, hcos⟩, (by rw [e, hsin]; norm_num : sin t = 9 / 41),
      (by rw [← hc, hcos]; norm_num : cos t = -(40 / 41))⟩
  · exact ⟨3, rfl, rfl, ⟨hsin, hcos⟩, (by rw [e, hsin]; norm_num : sin t = -(9 / 41)),
      (by rw [← hc, hcos]; norm_num : cos t = -(40 / 41))⟩

/-- The partner of a partner. -/
theorem mate_mate (a : Fin 12) : mate (mate a) = a := by decide +revert

/-- Two points with one shadow are a listed point and its partner. -/
theorem exists_listed {i j : Fin 2} {s t : ℝ} (hc : ordinate i s = ordinate j t) {n : ℤ}
    (hn : 3 * (abscissa i s - abscissa j t) = 4 * n)
    (hne : ¬ (i = j ∧ sin s = sin t ∧ cos s = cos t)) :
    ∃ a, (i = side a ∧ sin s = sin (par a) ∧ cos s = cos (par a)) ∧
      j = side (mate a) ∧ sin t = sin (par (mate a)) ∧ cos t = cos (par (mate a)) := by
  simp only [fun a => (sin_cos_par a).1, fun a => (sin_cos_par a).2]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    simp only [ordinate, abscissa, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hc hn
  · have hc' : cos s = cos t := by linarith
    refine absurd ⟨rfl, ?_, hc'⟩ hne
    have h1 : (n : ℝ) < 1 := by linarith [sin_le_one s, neg_one_le_sin t]
    have h2 : (-1 : ℝ) < n := by linarith [neg_one_le_sin s, sin_le_one t]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    have h3 : n = 0 := by omega
    rw [h3] at hn
    push_cast at hn
    linarith
  · obtain ⟨a, h1, h2, h3, h4⟩ := exists_meeting hc hn
    exact ⟨a, ⟨h1.symm, h3⟩, h2.symm, h4⟩
  · obtain ⟨a, h1, h2, h3, h4⟩ := exists_meeting hc.symm (n := -n) (by push_cast; linarith)
    exact ⟨mate a, ⟨h2.symm, h4⟩, by rw [mate_mate]; exact ⟨h1.symm, h3⟩⟩
  · obtain ⟨a, h1, h2, h3, h4⟩ := exists_self_meeting hc hn fun h => hne ⟨rfl, h⟩
    exact ⟨a, ⟨h1.symm, h3⟩, h2.symm, h4⟩

/-! ### The code of the projection -/

/-- The velocity of a point of the annulus. -/
theorem hasDerivAt_polar {ε : ℝ} (i : Fin 2) (s : ℝ) :
    HasDerivAt (fun s => (1 - ε * (1 / 2 + ordinate i s / 4)) * cos (3 * π / 2 * abscissa i s))
      (ε / 4 * ((![200 / 123, 1] : Fin 2 → ℝ) i * sin s) * cos (3 * π / 2 * abscissa i s) -
        (1 - ε * (1 / 2 + ordinate i s / 4)) * (3 * π / 2) *
          ((![45 / 164, 1] : Fin 2 → ℝ) i * cos s) * sin (3 * π / 2 * abscissa i s)) s ∧
    HasDerivAt (fun s => (1 - ε * (1 / 2 + ordinate i s / 4)) * sin (3 * π / 2 * abscissa i s))
      (ε / 4 * ((![200 / 123, 1] : Fin 2 → ℝ) i * sin s) * sin (3 * π / 2 * abscissa i s) +
        (1 - ε * (1 / 2 + ordinate i s / 4)) * (3 * π / 2) *
          ((![45 / 164, 1] : Fin 2 → ℝ) i * cos s) * cos (3 * π / 2 * abscissa i s)) s := by
  have h1 : HasDerivAt (fun s => 3 * π / 2 * abscissa i s)
      (3 * π / 2 * ((![45 / 164, 1] : Fin 2 → ℝ) i * cos s)) s :=
    ((hasDerivAt_sin s).const_mul _).const_mul _
  have h2 : HasDerivAt (fun s => 1 - ε * (1 / 2 + ordinate i s / 4))
      (ε / 4 * ((![200 / 123, 1] : Fin 2 → ℝ) i * sin s)) s := by
    refine ((((((hasDerivAt_cos s).const_mul _).div_const 4).const_add _).const_mul ε).const_sub
      1).congr_deriv ?_
    ring
  exact ⟨(h2.mul h1.cos).congr_deriv (by ring), (h2.mul h1.sin).congr_deriv (by ring)⟩

/-- The determinant of the velocities of two points over one point of the annulus. -/
theorem det_polar (R A B A' B' c s : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    (A * c - R * B * s) * (A' * s + R * B' * c) - (A * s + R * B * c) * (A' * c - R * B' * s) =
      R * (A * B' - B * A') := by
  linear_combination (R * (A * B' - B * A')) * h

/-- A listed point and its partner have the same level, and the same position up to full turns. -/
theorem ordinate_mate (a : Fin 12) :
    ordinate (side a) (par a) = ordinate (side (mate a)) (par (mate a)) ∧
      cos (3 * π / 2 * abscissa (side a) (par a)) =
        cos (3 * π / 2 * abscissa (side (mate a)) (par (mate a))) ∧
      sin (3 * π / 2 * abscissa (side a) (par a)) =
        sin (3 * π / 2 * abscissa (side (mate a)) (par (mate a))) := by
  simp only [ordinate, abscissa, fun a => (sin_cos_par a).1, fun a => (sin_cos_par a).2]
  have e : 3 * π / 2 * (2 / 3) = π := by ring
  fin_cases a <;> simp [side, mate, sines, cosines, e] <;> norm_num

/-- The height and the direction of the crossings at the listed points. -/
theorem crossing_spec (b : Bool) (a : Fin 12) (ha : isHigh b a = true) :
    rise b (side (mate a)) (par (mate a)) < rise b (side a) (par a) ∧
      (isPositive b a = true → 0 < (![200 / 123, 1] : Fin 2 → ℝ) (side a) * sines a *
          ((![45 / 164, 1] : Fin 2 → ℝ) (side (mate a)) * cosines (mate a)) -
        (![45 / 164, 1] : Fin 2 → ℝ) (side a) * cosines a *
          ((![200 / 123, 1] : Fin 2 → ℝ) (side (mate a)) * sines (mate a))) ∧
      (isPositive b a = false → (![200 / 123, 1] : Fin 2 → ℝ) (side a) * sines a *
          ((![45 / 164, 1] : Fin 2 → ℝ) (side (mate a)) * cosines (mate a)) -
        (![45 / 164, 1] : Fin 2 → ℝ) (side a) * cosines a *
          ((![200 / 123, 1] : Fin 2 → ℝ) (side (mate a)) * sines (mate a)) < 0) := by
  simp only [rise, sin_two_mul, fun a => (sin_cos_par a).1, fun a => (sin_cos_par a).2]
  have h5 : 0 < √5 := by positivity
  cases b <;> fin_cases a <;> simp [isHigh] at ha <;>
    simp [side, mate, sines, cosines, isPositive] <;> constructor <;> nlinarith

/-- **The drawn link has the code.** -/
theorem isDiagramOf_code {b : Bool} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
    (hC : ∀ i s, C i s = !₂[(1 - ε * (1 / 2 + ordinate i s / 4)) * cos (3 * π / 2 * abscissa i s),
      (1 - ε * (1 / 2 + ordinate i s / 4)) * sin (3 * π / 2 * abscissa i s), ε * rise b i s]) :
    (code b).IsDiagramOf (direction b) C := by
  have hR : ∀ i s, 0 < 1 - ε * (1 / 2 + ordinate i s / 4) := fun i s => by
    nlinarith [abs_lt.1 (abs_ordinate_lt i s)]
  refine PD.isDiagramOf_of_passages C (q := side) (p := par) (τ := mate) (ov := isHigh b)
    (sgn := isPositive b) (slot := slot b) hC (fun i s => (hasDerivAt_polar i s).1)
    (fun i s => (hasDerivAt_polar i s).2) (fun i s => ?_) (fun a b => par_lt)
    (fun a b _ => par_sub_par_lt a b) (by decide) mate_mate (fun i j s t hx hy hne => ?_)
    (by cases b <;> decide) (by cases b <;> decide) (fun a _ => ?_) (fun a ha => ?_)
    (fun a ha => ?_) (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
    (by cases b <;> decide) (by cases b <;> decide) (by cases b <;> decide)
    (by cases b <;> decide) rfl
  · by_contra hcon
    push Not at hcon
    obtain ⟨e1, e2⟩ := hcon
    have h := sin_sq_add_cos_sq (3 * π / 2 * abscissa i s)
    have hA : ε / 4 * ((![200 / 123, 1] : Fin 2 → ℝ) i * sin s) = 0 := by
      linear_combination cos (3 * π / 2 * abscissa i s) * e1 +
        sin (3 * π / 2 * abscissa i s) * e2 - ε / 4 * ((![200 / 123, 1] : Fin 2 → ℝ) i * sin s) * h
    have hB : (1 - ε * (1 / 2 + ordinate i s / 4)) * (3 * π / 2) *
        ((![45 / 164, 1] : Fin 2 → ℝ) i * cos s) = 0 := by
      linear_combination cos (3 * π / 2 * abscissa i s) * e2 -
        sin (3 * π / 2 * abscissa i s) * e1 - (1 - ε * (1 / 2 + ordinate i s / 4)) * (3 * π / 2) *
          ((![45 / 164, 1] : Fin 2 → ℝ) i * cos s) * h
    have hi : (![200 / 123, 1] : Fin 2 → ℝ) i ≠ 0 ∧ (![45 / 164, 1] : Fin 2 → ℝ) i ≠ 0 := by
      fin_cases i <;> norm_num
    have hs : sin s = 0 := by simpa [h0.ne', hi.1] using hA
    have hc : cos s = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hB).resolve_left
      (mul_pos (hR i s) (by positivity)).ne')).resolve_left hi.2
    simpa [hs, hc] using sin_sq_add_cos_sq s
  · obtain ⟨hY, n, hn⟩ := exists_int_of_polar_eq h0 h1 (abs_ordinate_lt i s) (abs_ordinate_lt j t)
      hx hy
    exact exists_listed hY hn hne
  · obtain ⟨e1, e2, e3⟩ := ordinate_mate a
    rw [e1, e2, e3]
    exact ⟨rfl, rfl⟩
  · exact mul_lt_mul_of_pos_left (crossing_spec b a ha).1 h0
  · obtain ⟨e1, e2, e3⟩ := ordinate_mate a
    obtain ⟨-, h2, h3⟩ := crossing_spec b a ha
    have hpos : 0 < ε / 4 * ((1 - ε * (1 / 2 + ordinate (side (mate a)) (par (mate a)) / 4)) *
      (3 * π / 2)) := mul_pos (by linarith) (mul_pos (hR _ _) (by positivity))
    rw [e1, e2, e3, det_polar _ _ _ _ _ _ _ (sin_sq_add_cos_sq _)]
    simp only [fun a => (sin_cos_par a).1, fun a => (sin_cos_par a).2]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := mul_pos hpos (h2 h)
      linarith
    · have := mul_neg_of_pos_of_neg hpos (h3 h)
      linarith

end Knot.WhiteheadLink
