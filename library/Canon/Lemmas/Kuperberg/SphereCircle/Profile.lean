/-
A combing of the product of the 2-sphere and the circle: its two coefficient functions.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Basic

/-!
# The coefficients of a combing of the product of the 2-sphere and the circle

The product of the 2-sphere and the circle is punctured space modulo the dilation by `64`. At a
point `R (x, y, z)`, with `(x, y, z)` a unit vector and `1/8 ≤ R ≤ 8`, the combing has the
direction of `(φ x + z, φ y + G, φ z - x)`, with `φ = profilePhi R x y` and `G = profileG R y`.

* For `1/5 ≤ R ≤ 5` this is the image of `p ↦ p i` under a stereographic projection with the two
  centres `(∓ 9/41, 40/41, 0)` (`Kuperberg.SphereCircle.modelPhi`, `modelG`).
* At `R = 1/8`, which is `R = 8`, and at `R = 7` the combing has on the plane `z = 0` one zero of
  its tangential part, a saddle, at `(-1, 0, 0)` and at `(1, 0, 0)` (`discPhi`).
* In between the coefficients are linear in `R`.

## Main results

* `Kuperberg.SphereCircle.profile_south`: the combing is never a multiple of `(0, 1, 0)` by a
  non-negative number.
* `Kuperberg.SphereCircle.profile_eq_zero`: the zeros of the tangential part on `z = 0`.
* `Kuperberg.SphereCircle.profile_upper`, `profile_lower`, `profile_outer`: the sign tests which
  compare the combing with the lines of the fans.
-/

namespace Kuperberg.SphereCircle

/-- The second coordinate of the two centres of the fans. -/
noncomputable def fanH : ℝ := 40 / 41

/-- The distance of the two centres of the fans from the plane `x = 0`. -/
noncomputable def fanQ : ℝ := 9 / 41

/-- The centres of the fans have length one. -/
theorem fanH_sq_add_fanQ_sq : fanH ^ 2 + fanQ ^ 2 = 1 := by norm_num [fanH, fanQ]

/-- The radial coefficient of the model combing. -/
noncomputable def modelPhi (R y : ℝ) : ℝ := (fanH - R * y) / fanQ

/-- The horizontal coefficient of the model combing, for `R ≥ 1/5`. -/
noncomputable def modelG (R : ℝ) : ℝ := (R - (max R (1 / 5))⁻¹) / (2 * fanQ)

/-- The radial coefficient near the circles of the diagram, with the parameter `e`. -/
noncomputable def discPhi (e y : ℝ) : ℝ := e - y ^ 3 / 2 - y ^ 2

/-- The radial coefficient of the combing, for `1/8 ≤ R ≤ 8`. -/
noncomputable def profilePhi (R x y : ℝ) : ℝ :=
  if R ≤ 1 / 7 then discPhi (-(1 + x) / 4 + 14 * (R - 1 / 8) * x) y
  else if R ≤ 1 / 6 then discPhi (-1 / 4) y + 42 * (R - 1 / 7) * (-1 - discPhi (-1 / 4) y)
  else if R ≤ 1 / 5 then -1 + 30 * (R - 1 / 6) * (modelPhi (1 / 5) y + 1)
  else if R ≤ 5 then modelPhi R y
  else if R ≤ 6 then modelPhi 5 y + (R - 5) * (discPhi (1 / 4) y - modelPhi 5 y)
  else if R ≤ 7 then discPhi (1 / 4 - (R - 6) * x / 4) y
  else discPhi ((1 - x) / 4 - (R - 7) / 2) y

/-- The horizontal coefficient of the combing, for `1/8 ≤ R ≤ 8`. -/
noncomputable def profileG (R y : ℝ) : ℝ :=
  if R ≤ 1 / 7 then y
  else if R ≤ 1 / 6 then y + 42 * (R - 1 / 7) * (-2 - y)
  else if R ≤ 1 / 5 then -2 + 30 * (R - 1 / 6) * (modelG (1 / 5) + 2)
  else if R ≤ 5 then modelG R
  else if R ≤ 6 then modelG 5 + (R - 5) * (y - modelG 5)
  else y

/-- The model coefficient at the inner end of its band. -/
theorem modelG_inner : modelG (1 / 5) = -(492 / 45) := by norm_num [modelG, fanQ]

/-- The model coefficient at the outer end of its band. -/
theorem modelG_outer : modelG 5 = 492 / 45 := by norm_num [modelG, fanQ]

/-- In its band the model coefficient is `(R - 1/R) / (2 q)`. -/
theorem modelG_eq {R : ℝ} (h : 1 / 5 ≤ R) : 2 * fanQ * R * modelG R = R ^ 2 - 1 := by
  rw [modelG, max_eq_left h]
  have : 0 < R := by linarith
  norm_num [fanQ]
  field_simp

/-- The radial coefficient depends continuously on all variables. -/
theorem continuous_profilePhi :
    Continuous fun a : ℝ × ℝ × ℝ => profilePhi a.1 a.2.1 a.2.2 := by
  unfold profilePhi modelPhi discPhi
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun a h => ?_
  all_goals norm_num [h]
  all_goals ring

/-- The horizontal coefficient depends continuously on both variables. -/
theorem continuous_profileG : Continuous fun a : ℝ × ℝ => profileG a.1 a.2 := by
  have hm : Continuous fun a : ℝ × ℝ => modelG a.1 := by
    unfold modelG
    refine (continuous_fst.sub ((continuous_fst.max continuous_const).inv₀ fun a => ?_)).div_const _
    have := le_max_right a.1 (1 / 5 : ℝ)
    exact ne_of_gt (by linarith)
  unfold profileG
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le hm ?_ (by fun_prop) continuous_const fun a h => ?_
  refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun a h => ?_
  all_goals norm_num [h]

/-- The two ends of the range carry the same radial coefficient. -/
theorem profilePhi_eight (x y : ℝ) : profilePhi 8 x y = profilePhi (1 / 8) x y := by
  norm_num [profilePhi, discPhi]
  ring

/-- The two ends of the range carry the same horizontal coefficient. -/
theorem profileG_eight (y : ℝ) : profileG 8 y = profileG (1 / 8) y := by
  norm_num [profileG]

section Bounds

variable {R x y w p : ℝ}

/-- A square coordinate of a point of the unit circle or sphere is at most one. -/
theorem abs_le_one_of_sq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : -1 ≤ a ∧ a ≤ 1 := by
  constructor <;> nlinarith

/-- The sign test near the origin, for the coefficient of the circles: it holds when
`e ≤ (1 - p) / 4`. -/
theorem discPhi_le {e : ℝ} (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1) (hw : 0 ≤ w) (hp : 0 < p)
    (he : e ≤ (1 - p) / 4) : discPhi e y * p ≤ w := by
  obtain ⟨hp1, hp2⟩ := abs_le_one_of_sq hs
  have hy : -1 ≤ y ∧ y ≤ 1 := abs_le_one_of_sq (a := y) (b := p) (c := w) (by linarith)
  have hw1 : w ≤ 1 := by nlinarith
  have h1 : -(y ^ 3) / 2 - y ^ 2 ≤ -(y ^ 2) / 2 := by nlinarith [sq_nonneg y]
  have h2 : discPhi e y * p ≤ ((1 - p) / 4 - y ^ 2 / 2) * p :=
    mul_le_mul_of_nonneg_right (by unfold discPhi; linarith) hp.le
  have h3 : (1 - p) * p ≤ (y ^ 2 + w ^ 2) * p := by nlinarith
  nlinarith [mul_nonneg hp.le (sq_nonneg y)]

/-- The sign test near infinity, for the coefficient of the circles: it holds when
`-(1 - p) / 4 ≤ e`. -/
theorem le_discPhi {e : ℝ} (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1) (hw : 0 ≤ w) (hp : 0 < p)
    (he : -(1 - p) / 4 ≤ e) : 0 ≤ (discPhi e y + 2 * y * y) * p + w := by
  obtain ⟨hp1, hp2⟩ := abs_le_one_of_sq hs
  have hy : -1 ≤ y ∧ y ≤ 1 := abs_le_one_of_sq (a := y) (b := p) (c := w) (by linarith)
  have hw1 : w ≤ 1 := by nlinarith
  have h1 : y ^ 2 / 2 ≤ -(y ^ 3) / 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have h2 : (-(1 - p) / 4 + y ^ 2 / 2) * p ≤ (discPhi e y + 2 * y * y) * p :=
    mul_le_mul_of_nonneg_right (by unfold discPhi; nlinarith) hp.le
  have h3 : (1 - p) * p ≤ (y ^ 2 + w ^ 2) * p := by nlinarith
  nlinarith [mul_nonneg hp.le (sq_nonneg y)]

/-- A convex combination of two numbers which are at most a bound is at most this bound. -/
theorem lerp_le {a b c t : ℝ} (ha : a ≤ c) (hb : b ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    a + t * (b - a) ≤ c := by
  nlinarith [mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht')]

/-- A convex combination of two numbers which are at least a bound is at least this bound. -/
theorem le_lerp {a b c t : ℝ} (ha : c ≤ a) (hb : c ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    c ≤ a + t * (b - a) := by
  nlinarith [mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht')]

/-- A convex combination of two numbers below a bound is below this bound. -/
theorem lerp_lt {a b c t : ℝ} (ha : a < c) (hb : b < c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    a + t * (b - a) < c :=
  (lerp_le (le_max_left a b) (le_max_right a b) ht ht').trans_lt (max_lt ha hb)

/-- The sign test between the inner radii `1/6` and `1/5`. -/
theorem profile_inner (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1) (h1 : 1 / 6 ≤ R) (h2 : R ≤ 1 / 5) :
    -2 + 30 * (R - 1 / 6) * (modelG (1 / 5) + 2) +
      (-1 + 30 * (R - 1 / 6) * (modelPhi (1 / 5) y + 1)) * y ≤ 0 := by
  have hy : -1 ≤ y ∧ y ≤ 1 := abs_le_one_of_sq (a := y) (b := p) (c := w) (by linarith)
  have e1 : modelG (1 / 5) + modelPhi (1 / 5) y * y ≤ 0 := by
    rw [modelG_inner]
    norm_num [modelPhi, fanH, fanQ]
    nlinarith [sq_nonneg y]
  have h := lerp_le (a := -2 - y) (b := modelG (1 / 5) + modelPhi (1 / 5) y * y) (c := 0)
    (t := 30 * (R - 1 / 6)) (by linarith) e1 (by linarith) (by linarith)
  linarith

/-- The sign test for the upper handlebody near its inner circle: at the point `R (-p, y, w)`. -/
theorem profile_upper_inner (hR : 1 / 8 ≤ R) (hR' : R ≤ 1 / 7) (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1)
    (hw : 0 ≤ w) (hp : 0 < p) : profilePhi R (-p) y * p ≤ w := by
  obtain ⟨hp1, hp2⟩ := abs_le_one_of_sq hs
  rw [profilePhi, if_pos hR']
  exact discPhi_le hs hw hp (by nlinarith)

/-- The sign test for the upper handlebody: at the point `R (-p, y, w)`. -/
theorem profile_upper (hR : 1 / 8 ≤ R) (hR' : R ≤ 8) (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1)
    (hw : 0 ≤ w) (hp : 0 < p) :
    (1 / 5 ≤ R ∧ R ≤ 5 ∧ profilePhi R (-p) y = modelPhi R y ∧ profileG R y = modelG R) ∨
      (R ≤ 1 / 5 ∧
        (profilePhi R (-p) y * p ≤ w ∨ profileG R y + profilePhi R (-p) y * y ≤ 0)) ∨
      (5 ≤ R ∧ 0 ≤ (profilePhi R (-p) y + 2 * profileG R y * y) * p + w) := by
  obtain ⟨hp1, hp2⟩ := abs_le_one_of_sq hs
  unfold profilePhi profileG
  split_ifs with h1 h2 h3 h4 h5 h6
  · refine Or.inr (Or.inl ⟨by linarith, Or.inl (discPhi_le hs hw hp ?_)⟩)
    nlinarith
  · refine Or.inr (Or.inl ⟨by linarith, Or.inl ?_⟩)
    have h := lerp_le (a := discPhi (-1 / 4) y * p) (b := -p) (c := w) (t := 42 * (R - 1 / 7))
      (discPhi_le hs hw hp (by linarith)) (by linarith) (by linarith) (by linarith)
    linarith
  · exact Or.inr (Or.inl ⟨h3, Or.inr (profile_inner hs (by linarith) h3)⟩)
  · exact Or.inl ⟨by linarith, h4, rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
    have e1 : 0 ≤ (modelPhi 5 y + 2 * modelG 5 * y) * p + w := by
      have hy : -1 ≤ y ∧ y ≤ 1 := abs_le_one_of_sq (a := y) (b := p) (c := w) (by linarith)
      have : 0 ≤ modelPhi 5 y + 2 * modelG 5 * y := by
        rw [modelG_outer]
        norm_num [modelPhi, fanH, fanQ]
        linarith
      positivity
    have h := le_lerp e1 (le_discPhi hs hw hp (e := 1 / 4) (by linarith)) (t := R - 5)
      (by linarith) (by linarith)
    linarith
  · refine Or.inr (Or.inr ⟨by linarith, le_discPhi hs hw hp ?_⟩)
    nlinarith
  · refine Or.inr (Or.inr ⟨by linarith, le_discPhi hs hw hp ?_⟩)
    linarith

/-- The sign test for the lower handlebody up to the radius `7`: at the point `R (p, y, -w)`. -/
theorem profile_lower (hR : 1 / 8 ≤ R) (hR' : R ≤ 7) (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1)
    (hw : 0 ≤ w) (hp : 0 < p) :
    (1 / 5 ≤ R ∧ R ≤ 5 ∧ profilePhi R p y = modelPhi R y ∧ profileG R y = modelG R) ∨
      (R ≤ 1 / 5 ∧
        (profilePhi R p y * p ≤ w ∨ profileG R y + profilePhi R p y * y ≤ 0)) ∨
      (5 ≤ R ∧ 0 ≤ (profilePhi R p y + 2 * profileG R y * y) * p + w) := by
  obtain ⟨hp1, hp2⟩ := abs_le_one_of_sq hs
  unfold profilePhi profileG
  split_ifs with h1 h2 h3 h4 h5
  · refine Or.inr (Or.inl ⟨by linarith, Or.inl (discPhi_le hs hw hp ?_)⟩)
    nlinarith
  · refine Or.inr (Or.inl ⟨by linarith, Or.inl ?_⟩)
    have h := lerp_le (a := discPhi (-1 / 4) y * p) (b := -p) (c := w) (t := 42 * (R - 1 / 7))
      (discPhi_le hs hw hp (by linarith)) (by linarith) (by linarith) (by linarith)
    linarith
  · exact Or.inr (Or.inl ⟨h3, Or.inr (profile_inner hs (by linarith) h3)⟩)
  · exact Or.inl ⟨by linarith, h4, rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
    have e1 : 0 ≤ (modelPhi 5 y + 2 * modelG 5 * y) * p + w := by
      have hy : -1 ≤ y ∧ y ≤ 1 := abs_le_one_of_sq (a := y) (b := p) (c := w) (by linarith)
      have : 0 ≤ modelPhi 5 y + 2 * modelG 5 * y := by
        rw [modelG_outer]
        norm_num [modelPhi, fanH, fanQ]
        linarith
      positivity
    have h := le_lerp e1 (le_discPhi hs hw hp (e := 1 / 4) (by linarith)) (t := R - 5)
      (by linarith) (by linarith)
    linarith
  · refine Or.inr (Or.inr ⟨by linarith, le_discPhi hs hw hp ?_⟩)
    nlinarith

/-- The sign test for the lower handlebody between the radii `7` and `8`, seen from the origin:
at the point `R (p, y, -w) / 64`. -/
theorem profile_outer (hR : 7 ≤ R) (hR' : R ≤ 8) (hs : p ^ 2 + y ^ 2 + w ^ 2 = 1)
    (hw : 0 ≤ w) (hp : 0 < p) : profilePhi R p y * p ≤ w := by
  rcases hR.eq_or_lt with rfl | h7
  · norm_num [profilePhi]
    exact discPhi_le hs hw hp (by linarith)
  · have : profilePhi R p y = discPhi ((1 - p) / 4 - (R - 7) / 2) y := by
      simp only [profilePhi]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), if_neg (by linarith)]
    rw [this]
    exact discPhi_le hs hw hp (by linarith)

/-- On the axis `x = z = 0` the second coordinate of the combing is negative. -/
theorem profile_south (hR : 1 / 8 ≤ R) (hR' : R ≤ 8) (hy : y ^ 2 = 1) :
    profilePhi R 0 y * y + profileG R y < 0 := by
  have hy' : y = 1 ∨ y = -1 := sq_eq_one_iff.1 hy
  have hd : ∀ e, -1 / 4 ≤ e → e ≤ 1 / 4 → discPhi e y * y + y < 0 := by
    intro e he he'
    rcases hy' with rfl | rfl <;> norm_num [discPhi] <;> linarith
  unfold profilePhi profileG
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact hd _ (by linarith) (by linarith)
  · have h := lerp_lt (a := discPhi (-1 / 4) y * y + y) (b := -y - 2) (c := 0)
      (t := 42 * (R - 1 / 7)) (hd _ le_rfl (by norm_num))
      (by rcases hy' with rfl | rfl <;> norm_num) (by linarith) (by linarith)
    linarith
  · have h := lerp_lt (a := -y - 2) (b := modelPhi (1 / 5) y * y + modelG (1 / 5)) (c := 0)
      (t := 30 * (R - 1 / 6)) (by rcases hy' with rfl | rfl <;> norm_num)
      (by rw [modelG_inner]; rcases hy' with rfl | rfl <;> norm_num [modelPhi, fanH, fanQ])
      (by linarith) (by linarith)
    linarith
  · have hm := modelG_eq (R := R) (by linarith)
    have : 0 < R := by linarith
    rcases hy' with rfl | rfl <;> norm_num [modelPhi, fanH, fanQ] at hm ⊢ <;>
      nlinarith [sq_nonneg (R - 1)]
  · have h := lerp_lt (a := modelPhi 5 y * y + modelG 5) (b := discPhi (1 / 4) y * y + y) (c := 0)
      (t := R - 5)
      (by rw [modelG_outer]; rcases hy' with rfl | rfl <;> norm_num [modelPhi, fanH, fanQ])
      (hd _ (by norm_num) le_rfl) (by linarith) (by linarith)
    linarith
  · exact hd _ (by norm_num) (by norm_num)
  · exact hd _ (by linarith) (by linarith)

/-- The common zeros of the two coefficients on the unit circle `z = 0`: the two base points and
the two centres of the fans. -/
theorem profile_eq_zero (hR : 1 / 8 ≤ R) (hR' : R ≤ 8) (hs : x ^ 2 + y ^ 2 = 1)
    (hφ : profilePhi R x y = 0) (hG : profileG R y = 0) :
    ((R = 1 / 8 ∨ R = 8) ∧ x = -1 ∧ y = 0) ∨ (R = 7 ∧ x = 1 ∧ y = 0) ∨ (R = 1 ∧ y = fanH) := by
  have hx : x = 1 ∨ x = -1 ∨ y ≠ 0 := by
    rcases eq_or_ne y 0 with h | h
    · subst h
      rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by linarith) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hxb := abs_le_one_of_sq (a := x) (b := y) (c := 0) (by linarith)
  have hyb := abs_le_one_of_sq (a := y) (b := x) (c := 0) (by linarith)
  unfold profilePhi profileG at *
  split_ifs at hφ hG with h1 h2 h3 h4 h5 h6
  · subst hG
    norm_num [discPhi] at hφ
    rcases hx with rfl | rfl | h
    · exfalso; linarith
    · exact Or.inl ⟨Or.inl (by linarith), rfl, rfl⟩
    · exact absurd rfl h
  · exfalso
    unfold discPhi at hφ
    nlinarith [sq_nonneg y]
  · exfalso
    rw [modelG_inner] at hG
    nlinarith
  · refine Or.inr (Or.inr ?_)
    have hR1 : R = 1 := by
      have := modelG_eq (R := R) (by linarith)
      rw [hG, mul_zero] at this
      nlinarith
    subst hR1
    norm_num [modelPhi, fanH, fanQ] at hφ ⊢
    linarith
  · exfalso
    rw [modelG_outer] at hG
    norm_num [modelPhi, discPhi, fanH, fanQ] at hφ
    nlinarith [sq_nonneg y, mul_nonneg (sub_nonneg.2 h5) (neg_nonneg.2 (show y ≤ 0 by nlinarith))]
  · subst hG
    norm_num [discPhi] at hφ
    rcases hx with rfl | rfl | h
    · exact Or.inr (Or.inl ⟨by linarith, rfl, rfl⟩)
    · exfalso; linarith
    · exact absurd rfl h
  · subst hG
    norm_num [discPhi] at hφ
    rcases hx with rfl | rfl | h
    · exfalso; linarith
    · exact Or.inl ⟨Or.inr (by linarith), rfl, rfl⟩
    · exact absurd rfl h

end Bounds

end Kuperberg.SphereCircle
