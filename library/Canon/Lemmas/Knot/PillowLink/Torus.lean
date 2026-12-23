/-
The links over the arcs of slope one are torus links.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.PillowLink.Curve
import Canon.Lemmas.Knot.SphereRayFamily

/-!
# The closed two-braids among the links of Schubert's normal form

For `q = 1` the first coordinate of the curve over the pillowcase goes forward by `1` and back by
`1`, while the second one goes on.  So the curve winds around an axis, and it can be deformed into a
straight line on the Clifford torus.

## Main definitions and results

* `Knot.PillowLink.braid`: the deformation.
* `Knot.PillowLink.exists_isotopicB_braid`
-/

open Real Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot.PillowLink

/-- The first coordinate stays between `0` and `1`. -/
theorem across_one_mem_Icc (t : ℝ) : across 1 t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨k, s, hs, rfl⟩ := exists_add_int_mul_two_pi t
  rw [across_add_int_mul_two_pi, Int.cast_one, sub_self, mul_zero, add_zero]
  rcases le_or_gt s π with h | h
  · rw [across_of_mem ⟨hs.1, h⟩]
    exact clock_mem_Icc ⟨hs.1, h⟩
  · obtain ⟨r, rfl⟩ : ∃ r, r + π = s := ⟨s - π, by ring⟩
    have h0 : r ∈ Icc 0 π := ⟨by linarith, by linarith [hs.2]⟩
    obtain ⟨h1, h2⟩ := clock_mem_Icc h0
    rw [across_add_pi h0, Int.cast_one, one_mul]
    exact ⟨by linarith, by linarith⟩

/-- The first coordinate is on the same side of the middle as the point of the circle. -/
theorem cos_across_mul_cos_nonneg (t : ℝ) : 0 ≤ cos (π * across 1 t) * cos t := by
  have hpi := pi_pos
  have key : ∀ s ∈ Icc 0 π, 0 ≤ cos (π * clock s) * cos s := fun s hs => by
    have hhalf : clock (π / 2) = 1 / 2 := by
      have := clock_pi_sub (π / 2)
      rw [show π - π / 2 = π / 2 by ring] at this
      linarith
    have hm := strictMonoOn_clock.monotoneOn
    have h2 : π / 2 ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    obtain ⟨h0, h1⟩ := clock_mem_Icc hs
    rcases le_total s (π / 2) with h | h
    · have h3 := hm hs h2 h
      rw [hhalf] at h3
      exact mul_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
        (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hs.1]) h)
    · have h3 := hm h2 hs h
      rw [hhalf] at h3
      exact mul_nonneg_of_nonpos_of_nonpos
        (cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
        (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hs.2]))
  obtain ⟨k, s, hs, rfl⟩ := exists_add_int_mul_two_pi t
  rw [across_add_int_mul_two_pi, Int.cast_one, sub_self, mul_zero, add_zero, cos_add_int_mul_two_pi]
  rcases le_or_gt s π with h | h
  · rw [across_of_mem ⟨hs.1, h⟩]
    exact key s ⟨hs.1, h⟩
  · obtain ⟨r, rfl⟩ : ∃ r, r + π = s := ⟨s - π, by ring⟩
    have h0 : r ∈ Icc 0 π := ⟨by linarith, by linarith [hs.2]⟩
    rw [across_add_pi h0, Int.cast_one, one_mul, mul_sub, mul_one, cos_pi_sub, cos_add_pi,
      neg_mul_neg]
    exact key r h0

/-- The first coordinate moves forward above the equator and back below it. -/
theorem speed_sub_mul_sin_nonneg (t : ℝ) : 0 ≤ (speed t - speed (t - π)) * sin t := by
  rcases le_total 0 (sin t) with h | h
  · have : speed (t - π) = 0 := expNegInvGlue.zero_of_nonpos (by rw [sin_sub_pi]; linarith)
    rw [this, sub_zero]
    exact mul_nonneg (speed_nonneg t) h
  · have : speed t = 0 := expNegInvGlue.zero_of_nonpos h
    rw [this, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (speed_nonneg _)) h

/-! ### The deformation -/

/-- The first coordinate of the deformation. -/
def turn (u t : ℝ) : ℝ := (1 - u) * cos (π * across 1 t) + u * cos t

/-- The second coordinate in the pillowcase during the deformation. -/
def climb (p : ℕ) (c : ℤ) (u t : ℝ) : ℝ := c - p * ((1 - u) * clock (t - π) + u * (t / (2 * π)))

/-- The deformation of the curve for `q = 1` into a line on the Clifford torus. -/
def braid (p : ℕ) (c : ℤ) (u t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[turn u t, cos (π * climb p c u t), sin t,
    ((1 - u) * sin (π * across 1 t) + u) * sin (π * climb p c u t)]

variable {p : ℕ}

/-- The deformation begins with the curve over the pillowcase. -/
theorem braid_zero (c : ℤ) (t : ℝ) : braid p c 0 t = curve p 1 c t := by
  simp [braid, turn, climb, curve, lift, along]

/-- The velocity of the first coordinate. -/
theorem hasDerivAt_turn (u t : ℝ) : HasDerivAt (turn u)
    (-((1 - u) * (sin (π * across 1 t) * (π * (total⁻¹ * (speed t - speed (t - π)))))) -
      u * sin t) t := by
  have hd : HasDerivAt (fun s => clock (s - π)) (total⁻¹ * speed (t - π)) t := by
    simpa using (hasDerivAt_clock (t - π)).comp_sub_const t π
  have dx : HasDerivAt (fun s => π * across 1 s)
      (π * (total⁻¹ * speed t - ((1 : ℤ) : ℝ) * (total⁻¹ * speed (t - π)))) t :=
    ((hasDerivAt_clock t).sub (hd.const_mul _)).const_mul π
  refine ((dx.cos.const_mul (1 - u)).add ((hasDerivAt_cos t).const_mul u)).congr_deriv ?_
  push_cast
  ring

/-- The deformed curve turns around the axis. -/
theorem turn_pos {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    0 < turn u t * cos t - deriv (turn u) t * sin t := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  have h2 := mul_nonneg h1 (cos_across_mul_cos_nonneg t)
  have hs : 0 ≤ sin (π * across 1 t) := by
    obtain ⟨h3, h4⟩ := across_one_mem_Icc t
    exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  have h3 := mul_nonneg h1 (mul_nonneg (mul_nonneg hs (mul_pos pi_pos (inv_pos.2 total_pos)).le)
    (speed_sub_mul_sin_nonneg t))
  have h4 := sin_sq_add_cos_sq t
  rw [(hasDerivAt_turn u t).deriv, turn]
  have : 0 < u := hu.1
  nlinarith

/-- The first coordinate has the period `2π`. -/
theorem turn_add_int_mul_two_pi (u t : ℝ) (k : ℤ) : turn u (t + k * (2 * π)) = turn u t := by
  rw [turn, turn, across_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  simp

/-- The deformed curve turns once around the axis in every period. -/
theorem exists_of_turn_eq {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {s t μ : ℝ} (hμ : 0 < μ)
    (h0 : turn u s = μ * turn u t) (h2 : sin s = μ * sin t) : ∃ k : ℤ, s = t + k * (2 * π) := by
  obtain ⟨k, s, hs, rfl⟩ := exists_add_int_mul_two_pi s
  obtain ⟨l, t, ht, rfl⟩ := exists_add_int_mul_two_pi t
  rw [turn_add_int_mul_two_pi, turn_add_int_mul_two_pi] at h0
  rw [sin_add_int_mul_two_pi, sin_add_int_mul_two_pi] at h2
  suffices h : s = t from ⟨k - l, by rw [h]; push_cast; ring⟩
  -- away from the two returns the ratio of the two coordinates falls
  have hratio : ∀ {a b : ℝ}, (∀ x ∈ Ioo a b, sin x ≠ 0) → s ∈ Ioo a b → t ∈ Ioo a b → s = t := by
    intro a b hab hsa hta
    have hanti : StrictAntiOn (fun x => turn u x / sin x) (Ioo a b) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo a b) (fun x hx => ?_) fun x hx => ?_
      · exact ((hasDerivAt_turn u x).continuousAt.div continuous_sin.continuousAt
          (hab x hx)).continuousWithinAt
      · rw [interior_Ioo] at hx
        have hd := (hasDerivAt_turn u x).differentiableAt.hasDerivAt.div (hasDerivAt_sin x)
          (hab x hx)
        have hp : 0 < sin x ^ 2 := by have := hab x hx; positivity
        rw [show (fun x => turn u x / sin x) = turn u / sin from rfl, hd.deriv]
        exact div_neg_of_neg_of_pos (by linarith [turn_pos hu x]) hp
    refine hanti.injOn hsa hta ?_
    show turn u s / sin s = turn u t / sin t
    rw [h0, h2, mul_div_mul_left _ _ hμ.ne']
  have hneg : ∀ {x : ℝ}, x ∈ Ioo π (2 * π) → sin x < 0 := fun {x} hx => by
    have := sin_pos_of_pos_of_lt_pi (x := x - π) (by linarith [hx.1]) (by linarith [hx.2])
    rw [sin_sub_pi] at this
    linarith
  have hcases : ∀ {x : ℝ}, x ∈ Ico 0 (2 * π) → x = 0 ∨ x = π ∨ x ∈ Ioo 0 π ∨ x ∈ Ioo π (2 * π) :=
    fun {x} hx => by
      rcases lt_trichotomy x π with h | h | h
      · rcases hx.1.eq_or_lt with h' | h'
        · exact .inl h'.symm
        · exact .inr (.inr (.inl ⟨h', h⟩))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr ⟨h, hx.2⟩))
  have t0 : turn u 0 = 1 := by
    simp [turn, across_of_mem (q := 1) (left_mem_Icc.2 pi_pos.le)]
  have tp : turn u π = -1 := by
    simp [turn, across_of_mem (q := 1) (right_mem_Icc.2 pi_pos.le)]
    ring
  have hpos : ∀ {x : ℝ}, x ∈ Ioo 0 π → 0 < sin x := fun {x} hx => sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rcases hcases hs with rfl | rfl | h | h <;> rcases hcases ht with rfl | rfl | h' | h'
  · rfl
  · rw [t0, tp] at h0
    linarith
  · have := mul_pos hμ (hpos h')
    rw [← h2] at this
    simp at this
  · have := mul_neg_of_pos_of_neg hμ (hneg h')
    rw [← h2] at this
    simp at this
  · rw [t0, tp] at h0
    linarith
  · rfl
  · have := mul_pos hμ (hpos h')
    rw [← h2] at this
    simp at this
  · have := mul_neg_of_pos_of_neg hμ (hneg h')
    rw [← h2] at this
    simp at this
  · have := hpos h
    simp [h2] at this
  · have := hpos h
    simp [h2] at this
  · exact hratio (fun x hx => (hpos hx).ne') h h'
  · have := hpos h
    linarith [mul_neg_of_pos_of_neg hμ (hneg h')]
  · have := hneg h
    simp [h2] at this
  · have := hneg h
    simp [h2] at this
  · have := hneg h
    linarith [mul_pos hμ (hpos h')]
  · exact hratio (fun x hx => (hneg hx).ne) h h'

/-- The deformation is smooth. -/
theorem contDiff_braid (p : ℕ) (c : ℤ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => braid p c z.1 z.2 := by
  have hu : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - z.1 := contDiff_const.sub contDiff_fst
  have hx : ContDiff ℝ ∞ fun z : ℝ × ℝ => π * across 1 z.2 :=
    contDiff_const.mul ((contDiff_across 1).comp contDiff_snd)
  have hy : ContDiff ℝ ∞ fun z : ℝ × ℝ => π * climb p c z.1 z.2 :=
    contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
      ((hu.mul (contDiff_clock.comp (contDiff_snd.sub contDiff_const))).add
        (contDiff_fst.mul (contDiff_snd.div_const _)))))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hu.mul (contDiff_cos.comp hx)).add (contDiff_fst.mul (contDiff_cos.comp contDiff_snd))
  · exact contDiff_cos.comp hy
  · exact contDiff_sin.comp contDiff_snd
  · exact ((hu.mul (contDiff_sin.comp hx)).add contDiff_fst).mul (contDiff_sin.comp hy)

/-- Whole periods change the second coordinate by multiples of `p`. -/
theorem climb_add_int_mul_two_pi (c : ℤ) (u t : ℝ) (k : ℤ) :
    climb p c u (t + k * (2 * π)) = climb p c u t - k * p := by
  have hpi := pi_pos.ne'
  rw [climb, climb, show t + k * (2 * π) - π = t - π + k * (2 * π) by ring,
    clock_add_int_mul_two_pi]
  field_simp
  ring

/-- At every stage of the deformation the curves meet every ray at most once. -/
theorem exists_of_braid_eq_smul {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {c c' : ℤ} {t t' μ : ℝ}
    (hμ : 0 < μ) (h : braid p c u t = μ • braid p c' u t') :
    ∃ k : ℤ, t' = t + k * (2 * π) ∧ (2 : ℤ) ∣ c' - c - k * p := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [braid_zero, braid_zero] at h
    exact exists_of_curve_eq_smul isCoprime_one_right odd_one hμ h
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, hu.2⟩
  have e : ∀ i, braid p c u t i = μ * braid p c' u t' i := fun i => by rw [h]; rfl
  have e0 : turn u t = μ * turn u t' := e 0
  have e1 : cos (π * climb p c u t) = μ * cos (π * climb p c' u t') := e 1
  have e2 : sin t = μ * sin t' := e 2
  have e3 : ((1 - u) * sin (π * across 1 t) + u) * sin (π * climb p c u t) =
      μ * (((1 - u) * sin (π * across 1 t') + u) * sin (π * climb p c' u t')) := e 3
  obtain ⟨k, rfl⟩ := exists_of_turn_eq hu' hμ e0 e2
  rw [turn_add_int_mul_two_pi] at e0
  rw [sin_add_int_mul_two_pi] at e2
  have hμ1 : μ = 1 := by
    have hp := turn_pos hu' t'
    by_contra hne
    have h1 : 1 - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have h2 : turn u t' = 0 := by
      have : (1 - μ) * turn u t' = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h1
    have h3 : sin t' = 0 := by
      have : (1 - μ) * sin t' = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h1
    rw [h2, h3] at hp
    simp at hp
  subst hμ1
  rw [one_mul] at e1 e3
  rw [across_add_int_mul_two_pi, Int.cast_one, sub_self, mul_zero, add_zero] at e3
  have hb : (1 - u) * sin (π * across 1 t') + u ≠ 0 := by
    obtain ⟨h3, h4⟩ := across_one_mem_Icc t'
    have hs : 0 ≤ sin (π * across 1 t') :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    have := mul_nonneg (show 0 ≤ 1 - u by linarith [hu.2]) hs
    linarith
  obtain ⟨l, hl⟩ := cos_sin_eq_iff.1 ⟨e1, mul_left_cancel₀ hb e3⟩
  refine ⟨-k, by push_cast; ring, -l, ?_⟩
  have h4 : climb p c u (t' + k * (2 * π)) - climb p c' u t' = 2 * l :=
    mul_left_cancel₀ pi_ne_zero (by linarith)
  rw [climb_add_int_mul_two_pi, climb, climb] at h4
  have h5 : ((c' - c - -k * p : ℤ) : ℝ) = ((2 * -l : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.cast_injective h5

/-- The link of the curves for `q = 1` is isotopic to a link of lines on the Clifford torus. -/
theorem exists_isotopicB_braid {n m : ℕ} (hm : 0 < m) {c : Fin n → ℤ} (hpm : (2 : ℤ) ∣ m * p)
    (hcm : ∀ i j (k : ℤ), (2 : ℤ) ∣ c j - c i - k * p → i = j ∧ (m : ℤ) ∣ k)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) =
      ‖curve p 1 (c i) (m * t)‖⁻¹ • curve p 1 (c i) (m * t)) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      (∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) =
        (√2)⁻¹ • !₂[cos (m * t), cos (π * (c i - p * (m * t / (2 * π)))), sin (m * t),
          sin (π * (c i - p * (m * t / (2 * π))))]) ∧ K.IsotopicB L := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hcurve : ∀ c t, 0 < ‖curve p 1 c t‖ := fun c t => norm_pos_iff.2 (lift_ne_zero _ _ _)
  have hself : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t (μ : ℝ), 0 < μ →
      braid p (c i) u (m * s) = μ • braid p (c j) u (m * t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun u hu i j s t μ hμ h => by
    obtain ⟨k, hk, hd⟩ := exists_of_braid_eq_smul hu hμ h
    obtain ⟨hij, a, rfl⟩ := hcm i j k hd
    refine ⟨hij, -a, ?_⟩
    have h1 : (m : ℝ) * (t - s) = m * (a * (2 * π)) := by push_cast at hk; linarith
    have h2 := mul_left_cancel₀ hm0.ne' h1
    push_cast
    linarith
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, braid p (c i) u (m * t) ≠ 0 := fun u hu i t h => by
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [braid_zero] at h
      exact lift_ne_zero _ _ _ h
    · have h0 : turn u (m * t) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      have h2 : sin (m * t) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
      have := turn_pos ⟨hu0, hu.2⟩ (m * t)
      rw [h0, h2] at this
      simp at this
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i,
      Function.Periodic (fun t => braid p (c i) u (m * t)) (2 * π) := fun u _ i t => by
    obtain ⟨a, ha⟩ := hpm
    have ha' : (m * p : ℝ) = 2 * a := by exact_mod_cast ha
    show braid p (c i) u (m * (t + 2 * π)) = braid p (c i) u (m * t)
    have hy : π * climb p (c i) u (m * t + (m : ℤ) * (2 * π)) =
        π * climb p (c i) u (m * t) - a * (2 * π) := by
      rw [climb_add_int_mul_two_pi]
      push_cast
      linear_combination (-π) * ha'
    rw [show (m : ℝ) * (t + 2 * π) = m * t + (m : ℤ) * (2 * π) by push_cast; ring, braid, braid,
      turn_add_int_mul_two_pi, hy, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi,
      sin_add_int_mul_two_pi, across_add_int_mul_two_pi, Int.cast_one, sub_self, mul_zero, add_zero]
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t (μ : ℝ),
      ∃ k, deriv (fun τ => braid p (c i) u (m * τ) k) t ≠ μ * braid p (c i) u (m * t) k := by
    intro u hu i t μ
    have hd : ∀ k, deriv (fun τ => braid p (c i) u (m * τ) k) t =
        m * deriv (fun τ => braid p (c i) u τ k) (m * t) := fun k =>
      deriv_comp_mul_left (m : ℝ) (fun s => braid p (c i) u s k) t
    rcases hu.1.eq_or_lt with rfl | hu0
    · obtain ⟨k, hk⟩ := exists_deriv_curve_ne (p := p) isCoprime_one_right odd_one (c i) (m * t)
        (μ / m)
      refine ⟨k, fun e => hk ?_⟩
      rw [hd] at e
      simp only [braid_zero] at e
      field_simp
      linarith
    · by_contra! h
      have h0 : m * deriv (turn u) (m * t) = μ * turn u (m * t) := (hd 0).symm.trans (h 0)
      have h2 : m * cos (m * t) = μ * sin (m * t) := by
        have := (hd 2).symm.trans (h 2)
        rwa [show (fun τ => braid p (c i) u τ 2) = sin from rfl, Real.deriv_sin] at this
      have h3 := mul_pos hm0 (turn_pos ⟨hu0, hu.2⟩ (m * t))
      have h4 : m * (turn u (m * t) * cos (m * t) - deriv (turn u) (m * t) * sin (m * t)) = 0 := by
        linear_combination turn u (m * t) * h2 - sin (m * t) * h0
      linarith
  obtain ⟨L, hL, hi⟩ := Link.exists_isotopic_of_rayFamily K (fun u i t => braid p (c i) u (m * t))
    (fun i => (contDiff_braid p (c i)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    hne hper hvel (fun u hu i s t μ hμ h => (hself u hu i i s t μ hμ h).2)
    (fun u hu i j hij s t μ hμ h => hij.ne (hself u hu i j s t μ hμ h).1)
    (fun i t => ⟨_, inv_pos.2 (hcurve (c i) (m * t)), by rw [hK]; simp only [braid_zero]⟩)
  refine ⟨L, fun i t => ?_, hi⟩
  have hb : braid p (c i) 1 (m * t) = !₂[cos (m * t), cos (π * (c i - p * (m * t / (2 * π)))),
      sin (m * t), sin (π * (c i - p * (m * t / (2 * π))))] := by
    simp [braid, turn, climb]
  have hn : ‖braid p (c i) 1 (m * t)‖ = √2 := by
    rw [hb, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_eq_abs, sq_abs]
    linarith [sin_sq_add_cos_sq (m * t),
      sin_sq_add_cos_sq (π * (c i - p * (m * t / (2 * π))))]
  rw [hL, hn, hb]

end Knot.PillowLink
