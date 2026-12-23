/-
Continuous angles on the plane slit along an axis.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle

/-!
# Angles on slit planes

A function of the plane with one zero `b` on the real axis has continuous angles on the plane slit
along the axis to the left or to the right of `b`. On either side of the axis two such angles differ
by an integer, which is read from the limits of the angles at `b`.

## Main definitions

* `rightSlit b`, `leftSlit b`: the plane without the points of the axis to the left of `b`, and to
  the right.
* `halfDisc b r ε`: a half disc about `b`, above or below the axis, without `b`.

## Main results

* `exists_isAngleOn_slit`: the angles.
* `IsAngleOn.slit_eq`: their difference.
* `IsAngleOn.exists_halfDisc_of_eq_mul`: the limits for two functions with a regular quotient.
-/

open Set Filter Kuperberg
open scoped Topology Real

namespace FurtherProofs.KuperbergFramed

/-- The plane without the points of the real axis to the left of `b` and without `b`. -/
def rightSlit (b : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ b < z.re}

/-- The plane without the points of the real axis to the right of `b` and without `b`. -/
def leftSlit (b : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re < b}

/-- The half disc of radius `r` about `b`, above the axis for `ε = 1` and below it for `ε = -1`,
with the two parts of the axis and without `b`. -/
def halfDisc (b r ε : ℝ) : Set ℂ := {z | z ≠ b ∧ ‖z - b‖ < r ∧ 0 ≤ ε * z.im}

variable {b r ε : ℝ} {f : ℂ → ℂ} {aR aL A : ℂ → ℝ}

/-- The slit plane is open. -/
theorem isOpen_rightSlit (b : ℝ) : IsOpen (rightSlit b) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)

/-- The slit plane is open. -/
theorem isOpen_leftSlit (b : ℝ) : IsOpen (leftSlit b) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt Complex.continuous_re continuous_const)

/-- The slit plane is star-shaped. -/
theorem isSimplyConnected_rightSlit (b : ℝ) : IsSimplyConnected (rightSlit b) := by
  refine isSimplyConnected_of_starConvex (x := ((b + 1 : ℝ) : ℂ)) (fun z hz s t hs ht hst => ?_)
    ⟨((b + 1 : ℝ) : ℂ), .inr (by simp)⟩
  have h1 : (s • ((b + 1 : ℝ) : ℂ) + t • z).im = t * z.im := by simp
  have h2 : (s • ((b + 1 : ℝ) : ℂ) + t • z).re = b + (s + t * (z.re - b)) := by
    simp
    linear_combination b * hst
  rcases ht.eq_or_lt with rfl | ht
  · refine .inr ?_
    rw [h2, show s = 1 by linarith]
    linarith
  · rcases hz with hz | hz
    · exact .inl (by rw [h1]; exact mul_ne_zero ht.ne' hz)
    · refine .inr ?_
      rw [h2]
      linarith [mul_pos ht (sub_pos.2 hz)]

/-- The slit plane is star-shaped. -/
theorem isSimplyConnected_leftSlit (b : ℝ) : IsSimplyConnected (leftSlit b) := by
  refine isSimplyConnected_of_starConvex (x := ((b - 1 : ℝ) : ℂ)) (fun z hz s t hs ht hst => ?_)
    ⟨((b - 1 : ℝ) : ℂ), .inr (by simp)⟩
  have h1 : (s • ((b - 1 : ℝ) : ℂ) + t • z).im = t * z.im := by simp
  have h2 : (s • ((b - 1 : ℝ) : ℂ) + t • z).re = b - (s + t * (b - z.re)) := by
    simp
    linear_combination b * hst
  rcases ht.eq_or_lt with rfl | ht
  · refine .inr ?_
    rw [h2, show s = 1 by linarith]
    linarith
  · rcases hz with hz | hz
    · exact .inl (by rw [h1]; exact mul_ne_zero ht.ne' hz)
    · refine .inr ?_
      rw [h2]
      linarith [mul_pos ht (sub_pos.2 hz)]

/-- **Continuous angles on the slit planes** of a function whose only zero is `b`. -/
theorem exists_isAngleOn_slit (hf : Continuous f) (h0 : ∀ z : ℂ, z ≠ b → f z ≠ 0) :
    (∃ a, IsAngleOn f a (rightSlit b)) ∧ ∃ a, IsAngleOn f a (leftSlit b) := by
  refine ⟨exists_isAngleOn (isSimplyConnected_rightSlit b) (isOpen_rightSlit b) hf.continuousOn
    fun z hz => h0 z ?_, exists_isAngleOn (isSimplyConnected_leftSlit b) (isOpen_leftSlit b)
    hf.continuousOn fun z hz => h0 z ?_⟩
  · rintro rfl
    rcases hz with hz | hz <;> simp at hz
  · rintro rfl
    rcases hz with hz | hz <;> simp at hz

/-- A half plane is connected. -/
theorem isPreconnected_halfPlane (ε : ℝ) : IsPreconnected {z : ℂ | 0 < ε * z.im} := by
  refine Convex.isPreconnected fun z hz w hw s t hs ht hst => ?_
  have h1 : (s • z + t • w).im = s * z.im + t * w.im := by simp
  simp only [mem_ofPred_eq] at hz hw ⊢
  rw [h1, mul_add, mul_left_comm, mul_left_comm ε]
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_mul, zero_add, show t = 1 by linarith, one_mul]
    exact hw
  · exact add_pos_of_pos_of_nonneg (mul_pos hs hz) (mul_nonneg ht hw.le)

/-- **The difference of two angles on the slit planes** above or below the axis, from the limits at
the zero of the two angles and of a third one on a half disc. -/
theorem IsAngleOn.slit_eq (hR : IsAngleOn f aR (rightSlit b)) (hL : IsAngleOn f aL (leftSlit b))
    (hA : IsAngleOn f A (halfDisc b r ε)) (hr : 0 < r) (hε : ε = 1 ∨ ε = -1) {p q P Q : ℝ}
    (hp : Tendsto (fun x : ℝ => aR ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 p))
    (hq : Tendsto (fun x : ℝ => aL ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 q))
    (hP : Tendsto (fun x : ℝ => A ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 P))
    (hQ : Tendsto (fun x : ℝ => A ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 Q)) :
    ∀ z : ℂ, 0 < ε * z.im → aL z = aR z + (q - p - (Q - P)) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hball : ∀ {z : ℂ}, ‖z - b‖ < r ↔ z ∈ Metric.ball (b : ℂ) r := by simp [dist_eq_norm]
  -- the half disc on either side of the zero is convex
  have hconn : ∀ δ : ℝ, IsPreconnected
      {z : ℂ | ‖z - b‖ < r ∧ 0 ≤ ε * z.im ∧ (z.im = 0 → 0 < δ * (z.re - b))} := fun δ => by
    refine Convex.isPreconnected fun z hz w hw s t hs ht hst => ?_
    obtain ⟨hz1, hz2, hz3⟩ := hz
    obtain ⟨hw1, hw2, hw3⟩ := hw
    have h1 : (s • z + t • w).im = s * z.im + t * w.im := by simp
    have h2 : (s • z + t • w).re = s * z.re + t * w.re := by simp
    refine ⟨hball.2 (convex_ball _ _ (hball.1 hz1) (hball.1 hw1) hs ht hst), ?_, fun h0 => ?_⟩
    · rw [h1, mul_add, mul_left_comm, mul_left_comm ε]
      exact add_nonneg (mul_nonneg hs hz2) (mul_nonneg ht hw2)
    · have h3 : s * (ε * z.im) + t * (ε * w.im) = 0 := by
        rw [h1] at h0
        linear_combination ε * h0
      have h4 := (add_eq_zero_iff_of_nonneg (mul_nonneg hs hz2) (mul_nonneg ht hw2)).1 h3
      have h5 : δ * ((s • z + t • w).re - b) =
          s * (δ * (z.re - b)) + t * (δ * (w.re - b)) := by
        rw [h2]
        linear_combination (δ * b) * hst
      rw [h5]
      rcases hs.eq_or_lt with rfl | hs'
      · have ht1 : t = 1 := by linarith
        subst ht1
        rw [zero_mul, zero_add, one_mul]
        exact hw3 ((mul_eq_zero.1 ((mul_eq_zero.1 h4.2).resolve_left one_ne_zero)).resolve_left hε0)
      · have hz0 := hz3 ((mul_eq_zero.1 ((mul_eq_zero.1 h4.1).resolve_left hs'.ne')).resolve_left
          hε0)
        rcases ht.eq_or_lt with rfl | ht'
        · rw [zero_mul, add_zero]
          exact mul_pos hs' hz0
        · exact add_pos (mul_pos hs' hz0) (mul_pos ht' (hw3 ((mul_eq_zero.1
            ((mul_eq_zero.1 h4.2).resolve_left ht'.ne')).resolve_left hε0)))
  have hdisc : ∀ δ : ℝ,
      {z : ℂ | ‖z - b‖ < r ∧ 0 ≤ ε * z.im ∧ (z.im = 0 → 0 < δ * (z.re - b))} ⊆ halfDisc b r ε :=
    fun δ z hz => ⟨fun h => by
      have := hz.2.2 (by rw [h, Complex.ofReal_im])
      rw [h, Complex.ofReal_re, sub_self, mul_zero] at this
      exact this.false, hz.1, hz.2.1⟩
  obtain ⟨m, hm⟩ := (hR.mono fun z (hz : z ∈ {z : ℂ | ‖z - b‖ < r ∧ 0 ≤ ε * z.im ∧
      (z.im = 0 → 0 < 1 * (z.re - b))}) => by
    by_cases h0 : z.im = 0
    · exact .inr (by linarith [hz.2.2 h0])
    · exact .inl h0).exists_int (hA.mono (hdisc 1)) (hconn 1)
  obtain ⟨n, hn⟩ := (hL.mono fun z (hz : z ∈ {z : ℂ | ‖z - b‖ < r ∧ 0 ≤ ε * z.im ∧
      (z.im = 0 → 0 < -1 * (z.re - b))}) => by
    by_cases h0 : z.im = 0
    · exact .inr (by linarith [hz.2.2 h0])
    · exact .inl h0).exists_int (hA.mono (hdisc (-1))) (hconn (-1))
  obtain ⟨l, hl⟩ := (hR.mono fun z (hz : z ∈ {z : ℂ | 0 < ε * z.im}) =>
    .inl (right_ne_zero_of_mul hz.ne')).exists_int (hL.mono fun z (hz : z ∈ {z : ℂ |
      0 < ε * z.im}) => .inl (right_ne_zero_of_mul hz.ne')) (isPreconnected_halfPlane ε)
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 r := Ioo_mem_nhdsGT hr
  have hm' : P = p + m := tendsto_nhds_unique hP ((hp.add_const (m : ℝ)).congr' (by
    filter_upwards [hnear] with x hx
    refine (hm _ ⟨?_, ?_, fun _ => ?_⟩).symm
    · rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact hx.2
    · rw [Complex.ofReal_im, mul_zero]
    · rw [Complex.ofReal_re]
      linarith [hx.1]))
  have hn' : Q = q + n := tendsto_nhds_unique hQ ((hq.add_const (n : ℝ)).congr' (by
    filter_upwards [hnear] with x hx
    refine (hn _ ⟨?_, ?_, fun _ => ?_⟩).symm
    · rw [Complex.ofReal_sub, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hx.1.le]
      exact hx.2
    · rw [Complex.ofReal_im, mul_zero]
    · rw [Complex.ofReal_re]
      linarith [hx.1]))
  -- a point of the half disc off the axis
  let z₀ : ℂ := ⟨b, ε * (r / 2)⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hz₀ : 0 < ε * z₀.im := by
    show 0 < ε * (ε * (r / 2))
    rw [← mul_assoc, hεε, one_mul]
    exact half_pos hr
  have hz₀' : ‖z₀ - b‖ < r := by
    have h1 : z₀ - b = (ε * (r / 2) : ℝ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · simp [z₀]
      · simp [z₀]
    rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos hr)]
    rcases hε with rfl | rfl <;> simp <;> linarith
  have h1 := hm z₀ ⟨hz₀', hz₀.le, fun h => (right_ne_zero_of_mul hz₀.ne' h).elim⟩
  have h2 := hn z₀ ⟨hz₀', hz₀.le, fun h => (right_ne_zero_of_mul hz₀.ne' h).elim⟩
  have h3 := hl z₀ hz₀
  intro z hz
  rw [hl z hz]
  linarith

/-- **Angles of two functions with a regular quotient.** If `f` is the product of `g` and a function
without a zero at `b`, the limits at `b` of an angle of `f` on a half disc, shifted by one number,
are those of an angle of `g`. -/
theorem IsAngleOn.exists_halfDisc_of_eq_mul {g m : ℂ → ℂ} {P Q : ℝ}
    (hA : IsAngleOn f A (halfDisc b r ε)) (hr : 0 < r) (hm : ∀ᶠ z in 𝓝 (b : ℂ), ContinuousAt m z)
    (hmb : m b ≠ 0) (hfg : ∀ᶠ z in 𝓝 (b : ℂ), f z = g z * m z)
    (hP : Tendsto (fun x : ℝ => A ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 P))
    (hQ : Tendsto (fun x : ℝ => A ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 Q)) :
    ∃ s > 0, ∃ (C : ℂ → ℝ) (l : ℝ), IsAngleOn g C (halfDisc b s ε) ∧
      Tendsto (fun x : ℝ => C ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (P + l)) ∧
      Tendsto (fun x : ℝ => C ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (Q + l)) := by
  have hslit : ∀ᶠ z in 𝓝 (b : ℂ), (m z / m b)⁻¹ ∈ Complex.slitPlane := by
    have h1 : ContinuousAt (fun z => (m z / m b)⁻¹) (b : ℂ) :=
      (hm.self_of_nhds.div_const _).inv₀ (div_ne_zero hmb hmb)
    refine h1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [div_self hmb, inv_one]
    exact Complex.one_mem_slitPlane
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hm.and hfg).and hslit)
  have hsub : ∀ z ∈ halfDisc b (min r s) ε, z ∈ halfDisc b r ε ∧ z ∈ Metric.ball (b : ℂ) s :=
    fun z hz => ⟨⟨hz.1, hz.2.1.trans_le (min_le_left _ _), hz.2.2⟩, by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hz.2.1.trans_le (min_le_right _ _)⟩
  -- the angle of the quotient
  let q : ℂ → ℝ := fun z => ((m z / m b)⁻¹).arg / (2 * π)
  have hq : IsAngleOn (fun z => (m z / m b)⁻¹) q (Metric.ball (b : ℂ) s) := by
    refine isAngleOn_arg (fun z hz => ContinuousAt.continuousWithinAt ?_) fun z hz => (hball z hz).2
    exact ((hball z hz).1.1.div_const _).inv₀ fun h0 =>
      Complex.slitPlane_ne_zero (hball z hz).2 (by rw [h0, inv_zero])
  have hqb : ContinuousAt q b :=
    (hq.continuousOn _ (Metric.mem_ball_self hs)).continuousAt (Metric.ball_mem_nhds _ hs)
  have hqb0 : q b = 0 := by
    show ((m b / m b)⁻¹).arg / (2 * π) = 0
    rw [div_self hmb, inv_one, Complex.arg_one, zero_div]
  have hlim : ∀ {u : ℝ → ℝ}, Tendsto u (𝓝[>] 0) (𝓝 b) →
      Tendsto (fun x : ℝ => q (u x : ℂ)) (𝓝[>] 0) (𝓝 0) := fun {u} hu => by
    have h := hqb.tendsto.comp ((Complex.continuous_ofReal.tendsto b).comp hu)
    rwa [hqb0] at h
  have h1 : Tendsto (fun x : ℝ => b + x) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun x : ℝ => b + x) (𝓝 0) (𝓝 (b + 0)) := (continuous_const_add b).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => b - x) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun x : ℝ => b - x) (𝓝 0) (𝓝 (b - 0)) := (continuous_sub_left b).tendsto 0
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨min r s, lt_min hr hs, fun z => A z + q z + ((m b)⁻¹).arg / (2 * π),
    ((m b)⁻¹).arg / (2 * π), ?_, ?_, ?_⟩
  · have h3 : IsAngleOn (fun _ : ℂ => (m b)⁻¹) (fun _ => ((m b)⁻¹).arg / (2 * π))
        (halfDisc b (min r s) ε) :=
      ⟨continuousOn_const, fun _ _ => isAngle_arg_div (inv_ne_zero hmb)⟩
    refine (((hA.mono fun z hz => (hsub z hz).1).mul (hq.mono fun z hz => (hsub z hz).2)).mul
      h3).congr fun z hz => ?_
    obtain ⟨⟨-, h4⟩, h5⟩ := hball z (hsub z hz).2
    have h6 : m z ≠ 0 := fun h0 => by
      rw [h0, zero_div, inv_zero] at h5
      exact Complex.zero_notMem_slitPlane h5
    rw [h4]
    field_simp
  · simpa using (hP.add (hlim h1)).add_const (((m b)⁻¹).arg / (2 * π))
  · simpa using (hQ.add (hlim h2)).add_const (((m b)⁻¹).arg / (2 * π))

end FurtherProofs.KuperbergFramed
