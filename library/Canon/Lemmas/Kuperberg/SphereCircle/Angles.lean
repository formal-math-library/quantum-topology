/-
The rotation and the twist along two circles of the product of the 2-sphere and the circle.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.SphereCircle.Profile
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The angles along the two circles

Along the circle at the angle `τ`, with the sign `ρ` (`1` for the lower and `-1` for the upper
circle), the combing has the direction
`((φ) x, (φ + 1) y, -x)`, with `(x, y) = ρ (cos τ, sin τ)` and `φ = circPhi ρ τ`. This file
gives continuous angles of the two pairs which measure the rotation and the twist.

## Main results

* `Kuperberg.SphereCircle.rotAngle_spec`: the rotation runs from `0` to `1/2`.
* `Kuperberg.SphereCircle.upperTwist_spec`: the twist of the upper circle runs from `1/4` to
  `3/4`.
* `Kuperberg.SphereCircle.lowerTwist_spec`: the twist of the lower circle runs from `3/4` to
  `5/4`.
-/

open scoped Topology Real
open Set Filter

namespace Kuperberg.SphereCircle

/-- A non-zero complex number has its argument, in full turns, as an angle. -/
theorem isAngle_arg {z : ℂ} (hz : z ≠ 0) : IsAngle z.re z.im (z.arg / (2 * π)) := by
  have e : 2 * π * (z.arg / (2 * π)) = z.arg := by field_simp
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq : z.re * z.re + z.im * z.im = ‖z‖ * ‖z‖ := by
    rw [← sq ‖z‖, Complex.sq_norm, Complex.normSq_apply]
  rw [IsAngle, e, Complex.cos_arg hz, Complex.sin_arg]
  refine ⟨by ring, ?_⟩
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_pos (by rw [hsq]; exact mul_pos hn hn) hn

/-- A positive multiple has the same angles. -/
theorem _root_.Kuperberg.IsAngle.smul {x y a c : ℝ} (h : IsAngle x y a) (hc : 0 < c) :
    IsAngle (c * x) (c * y) a :=
  ⟨by rw [mul_assoc c, mul_assoc c, h.1],
    by rw [mul_assoc c, mul_assoc c, ← mul_add]; exact mul_pos hc h.2⟩

/-- A pair with a quarter turn added. -/
theorem _root_.Kuperberg.IsAngle.quarter {x y a : ℝ} (h : IsAngle x y a) : IsAngle (-y) x (a + 1 / 4) := by
  have e : 2 * π * (a + 1 / 4) = 2 * π * a + π / 2 := by ring
  rw [IsAngle, e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The mirror image of a pair has the negative angle. -/
theorem _root_.Kuperberg.IsAngle.mirror {x y a : ℝ} (h : IsAngle x y a) : IsAngle x (-y) (-a) := by
  rw [IsAngle, mul_neg, Real.cos_neg, Real.sin_neg]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A pair with an eighth of a turn taken away, up to a positive factor. -/
theorem _root_.Kuperberg.IsAngle.eighth {x y a : ℝ} (h : IsAngle x y a) : IsAngle (x + y) (y - x) (a - 1 / 8) := by
  have e : 2 * π * (a - 1 / 8) = 2 * π * a - π / 4 := by ring
  rw [IsAngle, e, Real.sin_sub, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : (0 : ℝ) < √2 := by positivity
  refine ⟨by linear_combination √2 * h.1, ?_⟩
  nlinarith [mul_pos hs h.2]

/-- Two angles of one pair which differ by less than a full turn are equal. -/
theorem _root_.Kuperberg.IsAngle.unique {x y a b : ℝ} (ha : IsAngle x y a) (hb : IsAngle x y b)
    (h1 : a < b + 1) (h2 : b < a + 1) : a = b := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  set ca := Real.cos (2 * π * a)
  set sa := Real.sin (2 * π * a)
  set cb := Real.cos (2 * π * b)
  set sb := Real.sin (2 * π * b)
  have ea : ca ^ 2 + sa ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have eb : cb ^ 2 + sb ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hs : (x * ca + y * sa) * (sa * cb - ca * sb) = 0 := by
    linear_combination (ca * cb + sa * sb) * a1 - (ca ^ 2 + sa ^ 2) * b1
  have hs' : sa * cb - ca * sb = 0 := (mul_eq_zero.1 hs).resolve_left a2.ne'
  have hc : 0 < ca * cb + sa * sb := by
    have e : x * cb + y * sb = (x * ca + y * sa) * (ca * cb + sa * sb) := by
      linear_combination (-(x * cb) - y * sb) * ea + (x * sa - y * ca) * hs'
    rw [e] at b2
    exact (pos_iff_pos_of_mul_pos b2).1 a2
  have hone : Real.cos (2 * π * a - 2 * π * b) = 1 := by
    have h := Real.sin_sq_add_cos_sq (2 * π * a - 2 * π * b)
    rw [Real.sin_sub, hs', Real.cos_sub] at h
    rw [Real.cos_sub]
    rcases sq_eq_one_iff.1 (show (ca * cb + sa * sb) ^ 2 = 1 by linarith) with e | e
    · exact e
    · linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hone
  have hm' : (m : ℝ) = a - b := by
    have : (m : ℝ) * (2 * π) = (a - b) * (2 * π) := by rw [hm]; ring
    exact mul_right_cancel₀ (by positivity) this
  have : m = 0 := by
    have l1 : (m : ℝ) < (1 : ℤ) := by push_cast; linarith
    have l2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
    rw [Int.cast_lt] at l1 l2
    omega
  rw [this, Int.cast_zero] at hm'
  linarith

/-- Two continuous functions which agree at `b`, glued there. -/
theorem continuousOn_glue {a b c : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioc a b))
    (hg : ContinuousOn g (Ico b c)) (e : f b = g b) :
    ContinuousOn (fun t => if t ≤ b then f t else g t) (Ioo a c) := by
  refine ContinuousOn.if (fun t ht => ?_) (hf.mono ?_) (hg.mono ?_)
  · have : t = b := by
      have h := frontier_le_subset_eq continuous_id continuous_const ht.2
      simpa using h
    rw [this, e]
  · rintro t ⟨ht, ht'⟩
    rw [show closure {t : ℝ | t ≤ b} = Iic b from closure_Iic b] at ht'
    exact ⟨ht.1, ht'⟩
  · rintro t ⟨ht, ht'⟩
    have h : closure {t : ℝ | ¬t ≤ b} ⊆ Ici b :=
      closure_minimal (fun s hs => (not_le.1 hs).le) isClosed_Ici
    exact ⟨h ht', ht.2⟩

/-- The argument of a continuous complex function off the negative real axis is continuous. -/
theorem continuousOn_arg_comp {s : Set ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ t ∈ s, f t ∈ Complex.slitPlane) :
    ContinuousOn (fun t => (f t).arg / (2 * π)) s := fun t ht =>
  ((Complex.continuousAt_arg (h t ht)).comp hf.continuousAt).continuousWithinAt.div_const _

/-- A limit of the argument in full turns, computed from a positive multiple. -/
theorem tendsto_arg_turns {l : Filter ℝ} {f g : ℝ → ℂ} {c : ℝ → ℝ} {w : ℂ}
    (e : ∀ᶠ t in l, 0 < c t ∧ f t = (c t : ℂ) * g t) (hg : Tendsto g l (𝓝 w))
    (hw : w ∈ Complex.slitPlane) :
    Tendsto (fun t => (f t).arg / (2 * π)) l (𝓝 (w.arg / (2 * π))) := by
  refine (((Complex.continuousAt_arg hw).tendsto.comp hg).div_const (2 * π)).congr' ?_
  filter_upwards [e] with t ht
  rw [Function.comp_apply, ht.2, Complex.arg_real_mul _ ht.1]

/-- The radial coefficient along a circle. -/
noncomputable def circPhi (ρ τ : ℝ) : ℝ := discPhi (ρ * (1 - Real.cos τ) / 4) (ρ * Real.sin τ)

/-- The second coordinate of the combing along a circle. -/
noncomputable def circSecond (ρ τ : ℝ) : ℝ := (circPhi ρ τ + 1) * (ρ * Real.sin τ)

/-- The length of the combing along a circle. -/
noncomputable def circLength (ρ τ : ℝ) : ℝ :=
  √(circPhi ρ τ ^ 2 * Real.cos τ ^ 2 + circSecond ρ τ ^ 2 + Real.cos τ ^ 2)

/-- The pair which measures the rotation along a circle. -/
noncomputable def rotPair (ρ τ : ℝ) : ℂ :=
  ⟨Real.cos τ * Real.sin τ, ρ * ((1 - Real.cos τ) / 4 - Real.sin τ ^ 3 / 2)⟩

/-- The pair which measures the twist along a circle. -/
noncomputable def twistPair (ρ τ : ℝ) : ℂ :=
  ⟨circPhi ρ τ * Real.cos τ ^ 2,
    circPhi ρ τ ^ 2 * Real.cos τ ^ 2 + circSecond ρ τ ^ 2 - circSecond ρ τ * circLength ρ τ⟩

/-- The pair of the twist depends continuously on the angle. -/
theorem continuous_twistPair (ρ : ℝ) : Continuous (twistPair ρ) := by
  have h : Continuous fun τ => (circPhi ρ τ * Real.cos τ ^ 2,
      circPhi ρ τ ^ 2 * Real.cos τ ^ 2 + circSecond ρ τ ^ 2 - circSecond ρ τ * circLength ρ τ) := by
    unfold circLength circSecond circPhi discPhi
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

/-- The pair of the rotation depends continuously on the angle. -/
theorem continuous_rotPair (ρ : ℝ) : Continuous (rotPair ρ) := by
  have h : Continuous fun τ => (Real.cos τ * Real.sin τ,
      ρ * ((1 - Real.cos τ) / 4 - Real.sin τ ^ 3 / 2)) := by
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

/-- Half an angle as a quotient of sine and cosine, near an endpoint. -/
theorem one_sub_cos_eq {τ : ℝ} (h : 0 < 1 + Real.cos τ) :
    1 - Real.cos τ = Real.sin τ * (Real.sin τ / (1 + Real.cos τ)) := by
  rw [← mul_div_assoc, eq_div_iff h.ne']
  linear_combination -Real.sin_sq_add_cos_sq τ

/-- The quotient of the height of the rotation pair by the sine tends to zero at both
endpoints. -/
theorem tendsto_halfTan {a : ℝ} (hc : Real.cos a = 1) :
    ContinuousAt (fun τ => Real.sin τ / (1 + Real.cos τ)) a ∧
      ∀ᶠ τ in 𝓝 a, 0 < 1 + Real.cos τ :=
  ⟨Real.continuous_sin.continuousAt.div (by fun_prop) (by rw [hc]; norm_num),
    (continuous_const.add Real.continuous_cos).continuousAt.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < 1 + Real.cos a by rw [hc]; norm_num))⟩

/-- The rotation along the upper circle. -/
noncomputable def rotAngle (τ : ℝ) : ℝ :=
  if τ ≤ π then
    if τ ≤ π / 2 then (rotPair (-1) τ).arg / (2 * π)
    else 1 / 2 + (-rotPair (-1) τ).arg / (2 * π)
  else 3 / 4 + (Complex.I * rotPair (-1) τ).arg / (2 * π)

/-- The angle of a point of the imaginary axis. -/
theorem arg_turns_imag {z : ℂ} (h : z.re = 0) :
    (0 < z.im → z.arg / (2 * π) = 1 / 4) ∧ (z.im < 0 → z.arg / (2 * π) = -(1 / 4)) := by
  constructor <;> intro hi
  · rw [Complex.arg_eq_pi_div_two_iff.2 ⟨h, hi⟩]
    field_simp
    norm_num
  · rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨h, hi⟩]
    field_simp
    norm_num

/-- On the upper half of the circle the sine is not negative, on the lower half negative. -/
theorem sin_sign {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 2 * π) :
    (τ ≤ π → 0 ≤ Real.sin τ) ∧ (π < τ → Real.sin τ < 0) :=
  ⟨fun h => Real.sin_nonneg_of_nonneg_of_le_pi h0.le h, fun h => by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩

/-- Inside the circle the cosine is less than one. -/
theorem cos_lt_one {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 2 * π) : Real.cos τ < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one τ) fun h => ?_
  have hπ := Real.pi_pos
  exact h0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).1 h)

/-- The rotation along the upper circle is a continuous angle of its pair, from `0` to
`1/2`. -/
theorem rotAngle_spec :
    ContinuousOn rotAngle (Ioo 0 (2 * π)) ∧
      (∀ τ ∈ Ioo 0 (2 * π), IsAngle (rotPair (-1) τ).re (rotPair (-1) τ).im (rotAngle τ)) ∧
      Tendsto rotAngle (𝓝[>] 0) (𝓝 0) ∧ Tendsto rotAngle (𝓝[<] (2 * π)) (𝓝 (1 / 2)) := by
  have hπ := Real.pi_pos
  have hT := continuous_rotPair (-1)
  have h1 : ∀ τ ∈ Ioc 0 (π / 2), rotPair (-1) τ ∈ Complex.slitPlane := by
    intro τ hτ
    rcases hτ.2.eq_or_lt with rfl | h
    · exact Or.inr (by simp [rotPair]; norm_num)
    · exact Or.inl (mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1], h⟩)
        (Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith)))
  have h2 : ∀ τ ∈ Icc (π / 2) π, -rotPair (-1) τ ∈ Complex.slitPlane := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with h | h
    · subst h
      exact Or.inr (by simp [rotPair]; norm_num)
    rcases hτ.2.eq_or_lt with rfl | h'
    · exact Or.inr (by simp [rotPair])
    · refine Or.inl ?_
      have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith) h'
      show 0 < -(Real.cos τ * Real.sin τ)
      nlinarith
  have h3 : ∀ τ ∈ Ico π (2 * π), Complex.I * rotPair (-1) τ ∈ Complex.slitPlane := by
    intro τ hτ
    refine Or.inl ?_
    have hs : Real.sin τ ≤ 0 := by
      rcases hτ.1.eq_or_lt with rfl | h
      · simp
      · exact ((sin_sign (by linarith) hτ.2).2 h).le
    have hc := cos_lt_one (show 0 < τ by linarith [hτ.1]) hτ.2
    have h0 : Real.sin τ ^ 3 ≤ 0 := by nlinarith [sq_nonneg (Real.sin τ)]
    simp [rotPair]
    linarith
  have ne : ∀ {z : ℂ}, z ∈ Complex.slitPlane → z ≠ 0 := fun hz => Complex.slitPlane_ne_zero hz
  refine ⟨?_, fun τ hτ => ?_, ?_, ?_⟩
  · refine continuousOn_glue ?_ (continuousOn_const.add
      (continuousOn_arg_comp (continuous_const.mul hT) h3)) ?_
    · have := continuousOn_glue (a := (0 : ℝ)) (b := π / 2) (c := 2 * π)
        (continuousOn_arg_comp hT h1)
        (g := fun τ => if τ ≤ π then 1 / 2 + (-rotPair (-1) τ).arg / (2 * π)
          else 1 / 2 + (-rotPair (-1) π).arg / (2 * π)) ?_ ?_
      · refine (this.mono fun τ hτ => ⟨hτ.1, by linarith [hτ.2]⟩).congr fun τ hτ => ?_
        simp only
        rw [if_pos hτ.2]
      · refine ContinuousOn.if (fun t ht => ?_) ?_ ?_
        · have : t = π := by simpa using frontier_le_subset_eq continuous_id continuous_const ht.2
          rw [this]
        · refine (continuousOn_const.add (continuousOn_arg_comp hT.neg h2)).mono ?_
          rintro t ⟨ht, ht'⟩
          rw [show closure {t : ℝ | t ≤ π} = Iic π from closure_Iic π] at ht'
          exact ⟨ht.1, ht'⟩
        · exact continuousOn_const
      · rw [if_pos (by linarith), (arg_turns_imag (by simp [rotPair])).1
          (by simp [rotPair]; norm_num),
          (arg_turns_imag (by simp [rotPair])).2 (by simp [rotPair]; norm_num)]
        norm_num
    · rw [if_neg (by linarith), (arg_turns_imag (by simp [rotPair])).1
        (by simp [rotPair]),
        show (Complex.I * rotPair (-1) π).arg = 0 from
          Complex.arg_eq_zero_iff.2 ⟨by simp [rotPair]; norm_num, by simp [rotPair]⟩]
      norm_num
  · obtain ⟨h0, h2π⟩ := hτ
    rw [rotAngle]
    split_ifs with ha hb
    · exact isAngle_arg (ne (h1 τ ⟨h0, hb⟩))
    · have := (isAngle_arg (ne (h2 τ ⟨(not_le.1 hb).le, ha⟩))).quarter.quarter
      simp only [Complex.neg_re, Complex.neg_im, neg_neg] at this
      convert this using 1
      ring
    · have := (isAngle_arg (ne (h3 τ ⟨(not_le.1 ha).le, h2π⟩))).quarter.quarter.quarter
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, zero_add, neg_neg] at this
      convert this using 1
      ring
  · obtain ⟨hc, he⟩ := tendsto_halfTan Real.cos_zero
    set g : ℝ → ℝ := fun τ => -(Real.sin τ / (1 + Real.cos τ) / 4 - Real.sin τ ^ 2 / 2)
    have hg : Tendsto (fun τ => (Real.cos τ : ℂ) + (g τ : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousAt (fun τ => (Real.cos τ : ℂ) + (g τ : ℂ) * Complex.I) 0 := by
        fun_prop (disch := simp; norm_num)
      have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [g] using h'
    have := tendsto_arg_turns (f := rotPair (-1)) (c := Real.sin) ?_ hg (by simp)
    · rw [Complex.arg_one, zero_div] at this
      refine this.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < π / 2 by linarith)] with τ hτ
      rw [rotAngle, if_pos (by linarith [hτ.2]), if_pos hτ.2]
    filter_upwards [Ioo_mem_nhdsGT hπ, he.filter_mono nhdsWithin_le_nhds] with τ hτ hτ'
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2, Complex.ext ?_ ?_⟩
    · simp [rotPair, mul_comm, -Complex.ofReal_sin, -Complex.ofReal_cos]
    · have e := one_sub_cos_eq hτ'
      have hg' : g τ = _ := rfl
      simp [rotPair, e, -Complex.ofReal_sin, -Complex.ofReal_cos]
      rw [hg']
      ring
  · obtain ⟨hc, he⟩ := tendsto_halfTan Real.cos_two_pi
    set g : ℝ → ℝ := fun τ => Real.sin τ / (1 + Real.cos τ) / 4 - Real.sin τ ^ 2 / 2
    have hg : Tendsto (fun τ => -(g τ : ℂ) + (-(Real.cos τ) : ℂ) * Complex.I) (𝓝[<] (2 * π))
        (𝓝 (-Complex.I)) := by
      have h : ContinuousAt (fun τ => -(g τ : ℂ) + (-(Real.cos τ) : ℂ) * Complex.I) (2 * π) := by
        fun_prop (disch := simp; norm_num)
      have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
      simpa [g] using h'
    have := tendsto_arg_turns (f := fun τ => Complex.I * rotPair (-1) τ)
      (c := fun τ => -Real.sin τ) ?_ hg (Or.inr (by simp))
    · rw [Complex.arg_neg_I] at this
      have h' := this.const_add (3 / 4 : ℝ)
      rw [show 3 / 4 + -(π / 2) / (2 * π) = (1 / 2 : ℝ) by field_simp; norm_num] at h'
      refine h'.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show π < 2 * π by linarith)] with τ hτ
      rw [rotAngle, if_neg (not_le.2 hτ.1)]
    filter_upwards [Ioo_mem_nhdsLT (show π < 2 * π by linarith),
      he.filter_mono nhdsWithin_le_nhds] with τ hτ hτ'
    refine ⟨neg_pos.2 ((sin_sign (by linarith [hτ.1]) hτ.2).2 hτ.1), Complex.ext ?_ ?_⟩
    · have e := one_sub_cos_eq hτ'
      have hg' : g τ = _ := rfl
      simp [rotPair, e, -Complex.ofReal_sin, -Complex.ofReal_cos]
      rw [hg']
      ring
    · simp [rotPair, mul_comm, -Complex.ofReal_sin, -Complex.ofReal_cos]

/-- The twist along the upper circle. -/
noncomputable def upperTwist (τ : ℝ) : ℝ := 1 / 2 + (-twistPair (-1) τ).arg / (2 * π)

/-- The twist along the lower circle. -/
noncomputable def lowerTwist (τ : ℝ) : ℝ :=
  if τ ≤ π then
    if τ ≤ π / 2 then 1 / 2 + (-twistPair 1 τ).arg / (2 * π)
    else 5 / 8 + ((-1 + Complex.I) * twistPair 1 τ).arg / (2 * π)
  else 5 / 4 + (-Complex.I * twistPair 1 τ).arg / (2 * π)

/-- The twist pair divided by the sine, near an endpoint. -/
noncomputable def twistQuot (ρ τ : ℝ) : ℂ :=
  ⟨(ρ * (Real.sin τ / (1 + Real.cos τ) / 4) - ρ * Real.sin τ ^ 2 / 2 - Real.sin τ) *
      Real.cos τ ^ 2 * (ρ ^ 2),
    (ρ * (Real.sin τ / (1 + Real.cos τ) / 4) - ρ * Real.sin τ ^ 2 / 2 - Real.sin τ) *
        circPhi ρ τ * Real.cos τ ^ 2 +
      (circPhi ρ τ + 1) * ρ * circSecond ρ τ - (circPhi ρ τ + 1) * ρ * circLength ρ τ⟩

/-- The twist pair is the sine times the quotient. -/
theorem twistPair_eq_mul {ρ τ : ℝ} (hρ : ρ ^ 2 = 1) (h : 0 < 1 + Real.cos τ) :
    twistPair ρ τ = (Real.sin τ : ℂ) * twistQuot ρ τ := by
  have e := one_sub_cos_eq h
  have hφ : circPhi ρ τ = Real.sin τ *
      (ρ * (Real.sin τ / (1 + Real.cos τ) / 4) - ρ * Real.sin τ ^ 2 / 2 - Real.sin τ) := by
    rw [circPhi, discPhi, e]
    linear_combination (-(Real.sin τ) ^ 2 - ρ * Real.sin τ ^ 3 / 2) * hρ
  set m := ρ * (Real.sin τ / (1 + Real.cos τ) / 4) - ρ * Real.sin τ ^ 2 / 2 - Real.sin τ with hm
  refine Complex.ext ?_ ?_
  · simp [twistPair, twistQuot, ← hm, hφ, hρ, -Complex.ofReal_sin]
    ring
  · simp [twistPair, twistQuot, ← hm, circSecond, -Complex.ofReal_sin]
    linear_combination (circPhi ρ τ * Real.cos τ ^ 2) * hφ

/-- The quotient tends to `-ρ i` at an endpoint. -/
theorem tendsto_twistQuot {ρ a : ℝ} (hc : Real.cos a = 1) :
    Tendsto (twistQuot ρ) (𝓝 a) (𝓝 ((-ρ : ℝ) * Complex.I)) := by
  have hs : Real.sin a = 0 := by
    have := Real.sin_sq_add_cos_sq a
    rw [hc] at this
    simpa using this
  have h1 := (tendsto_halfTan hc).1
  have hp : ContinuousAt (fun τ =>
      ((ρ * (Real.sin τ / (1 + Real.cos τ) / 4) - ρ * Real.sin τ ^ 2 / 2 - Real.sin τ) *
        Real.cos τ ^ 2 * (ρ ^ 2),
      (ρ * (Real.sin τ / (1 + Real.cos τ) / 4) - ρ * Real.sin τ ^ 2 / 2 - Real.sin τ) *
          circPhi ρ τ * Real.cos τ ^ 2 +
        (circPhi ρ τ + 1) * ρ * circSecond ρ τ -
          (circPhi ρ τ + 1) * ρ * circLength ρ τ)) a := by
    unfold circLength circSecond circPhi discPhi
    fun_prop (disch := first | exact (show 1 + Real.cos a ≠ 0 by rw [hc]; norm_num) | norm_num)
  have h : ContinuousAt (twistQuot ρ) a :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.comp hp
  have e : twistQuot ρ a = ((-ρ : ℝ) : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_ <;> simp [twistQuot, circLength, circSecond, circPhi, discPhi, hs, hc]
  simpa [e] using h.tendsto

/-- The upper circle: the coefficient is negative, and where the pair is vertical it points up. -/
theorem twistPair_upper {τ : ℝ} (hτ : τ ∈ Ioo 0 (2 * π)) :
    -twistPair (-1) τ ∈ Complex.slitPlane := by
  obtain ⟨h0, h1⟩ := hτ
  have hc := cos_lt_one h0 h1
  have hs := Real.sin_sq_add_cos_sq τ
  have hs1 : Real.sin τ ≤ 1 := Real.sin_le_one τ
  have hφ : circPhi (-1) τ < 0 := by
    simp [circPhi, discPhi]
    nlinarith [sq_nonneg (Real.sin τ)]
  rcases eq_or_ne (Real.cos τ) 0 with hc0 | hc0
  · refine Or.inr ?_
    have hy : Real.sin τ = 1 ∨ Real.sin τ = -1 :=
      sq_eq_one_iff.1 (by rw [hc0] at hs; linarith)
    have hb : circSecond (-1) τ < 0 := by
      rcases hy with hy | hy <;> norm_num [circSecond, circPhi, discPhi, hc0, hy]
    have hl : 0 ≤ circLength (-1) τ := Real.sqrt_nonneg _
    simp [twistPair, hc0]
    nlinarith [mul_pos (neg_pos.2 hb) (neg_pos.2 hb)]
  · refine Or.inl ?_
    simp [twistPair]
    exact mul_neg_of_neg_of_pos hφ (pow_two_pos_of_ne_zero hc0)

/-- The twist along the upper circle is a continuous angle of its pair, from `1/4` to `3/4`. -/
theorem upperTwist_spec :
    ContinuousOn upperTwist (Ioo 0 (2 * π)) ∧
      (∀ τ ∈ Ioo 0 (2 * π), IsAngle (twistPair (-1) τ).re (twistPair (-1) τ).im (upperTwist τ)) ∧
      Tendsto upperTwist (𝓝[>] 0) (𝓝 (1 / 4)) ∧
      Tendsto upperTwist (𝓝[<] (2 * π)) (𝓝 (3 / 4)) := by
  have hπ := Real.pi_pos
  refine ⟨continuousOn_const.add (continuousOn_arg_comp (continuous_twistPair _).neg
    fun τ hτ => twistPair_upper hτ), fun τ hτ => ?_, ?_, ?_⟩
  · have := (isAngle_arg (Complex.slitPlane_ne_zero (twistPair_upper hτ))).quarter.quarter
    simp only [Complex.neg_re, Complex.neg_im, neg_neg] at this
    convert this using 1
    rw [upperTwist]
    ring
  · have h := tendsto_arg_turns (l := 𝓝[>] (0 : ℝ)) (f := fun τ => -twistPair (-1) τ)
      (g := fun τ => -twistQuot (-1) τ) (c := Real.sin) ?_
      ((tendsto_twistQuot Real.cos_zero).mono_left nhdsWithin_le_nhds).neg
      (Or.inr (by simp))
    · rw [(arg_turns_imag (z := -(((-(-1) : ℝ) : ℂ) * Complex.I)) (by simp)).2 (by simp)] at h
      have h' := h.const_add (1 / 2 : ℝ)
      norm_num at h'
      exact h'
    filter_upwards [Ioo_mem_nhdsGT hπ,
      (tendsto_halfTan Real.cos_zero).2.filter_mono nhdsWithin_le_nhds] with τ hτ hτ'
    exact ⟨Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2,
      by rw [twistPair_eq_mul (by norm_num) hτ', mul_neg]⟩
  · have h := tendsto_arg_turns (l := 𝓝[<] (2 * π)) (f := fun τ => -twistPair (-1) τ)
      (g := twistQuot (-1)) (c := fun τ => -Real.sin τ) ?_
      ((tendsto_twistQuot Real.cos_two_pi).mono_left nhdsWithin_le_nhds)
      (Or.inr (by simp))
    · rw [(arg_turns_imag (z := ((-(-1) : ℝ) : ℂ) * Complex.I) (by simp)).1 (by simp)] at h
      have h' := h.const_add (1 / 2 : ℝ)
      norm_num at h'
      exact h'
    filter_upwards [Ioo_mem_nhdsLT (show π < 2 * π by linarith),
      (tendsto_halfTan Real.cos_two_pi).2.filter_mono nhdsWithin_le_nhds] with τ hτ hτ'
    exact ⟨neg_pos.2 ((sin_sign (by linarith [hτ.1]) hτ.2).2 hτ.1),
      by rw [twistPair_eq_mul (by norm_num) hτ', Complex.ofReal_neg, neg_mul]⟩

/-- The three ranges of the lower circle with the branches of the argument. -/
theorem twistPair_lower {τ : ℝ} :
    (τ ∈ Ioc 0 (π / 2) → -twistPair 1 τ ∈ Complex.slitPlane) ∧
      (τ ∈ Icc (π / 2) π → (-1 + Complex.I) * twistPair 1 τ ∈ Complex.slitPlane) ∧
      (τ ∈ Ico π (2 * π) → -Complex.I * twistPair 1 τ ∈ Complex.slitPlane) := by
  have hπ := Real.pi_pos
  have hs := Real.sin_sq_add_cos_sq τ
  have hs1 := Real.sin_le_one τ
  have hs2 := Real.neg_one_le_sin τ
  have hc1 := Real.cos_le_one τ
  have hL : √(circSecond 1 τ ^ 2) ≤ circLength 1 τ :=
    Real.sqrt_le_sqrt (by
      nlinarith [mul_nonneg (sq_nonneg (circPhi 1 τ)) (sq_nonneg (Real.cos τ)),
        sq_nonneg (Real.cos τ)])
  rw [Real.sqrt_sq_eq_abs] at hL
  have hL0 : 0 ≤ circLength 1 τ := Real.sqrt_nonneg _
  have hb : circSecond 1 τ = (circPhi 1 τ + 1) * Real.sin τ := by simp [circSecond]
  have hφ : circPhi 1 τ = (1 - Real.cos τ) / 4 - Real.sin τ ^ 3 / 2 - Real.sin τ ^ 2 := by
    simp [circPhi, discPhi]
  refine ⟨fun hτ => ?_, fun hτ => ?_, fun hτ => ?_⟩
  · have hs0 : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2])
    rcases hτ.2.eq_or_lt with rfl | h
    · refine Or.inr ?_
      have hb' : circSecond 1 (π / 2) = -(1 / 4) := by norm_num [hb, hφ]
      simp [twistPair, hb']
      nlinarith
    · refine Or.inl ?_
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1], h⟩
      have hneg : circPhi 1 τ < 0 := by
        rw [hφ]
        nlinarith [pow_pos hs0 3]
      simp [twistPair]
      exact mul_neg_of_neg_of_pos hneg (pow_pos hc 2)
  · have hs0 : 0 ≤ Real.sin τ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hτ.1]) hτ.2
    have hcle : Real.cos τ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hτ.1 (by linarith [hτ.2])
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    rw [not_or, not_not, not_lt] at h
    simp [twistPair] at h
    obtain ⟨e2, e1⟩ := h
    set P1 := circPhi 1 τ * Real.cos τ ^ 2
    have hP1 : 0 ≤ P1 := by linarith
    rcases lt_trichotomy (circPhi 1 τ) 0 with hneg | hz | hpos
    · have hc0 : Real.cos τ = 0 := by
        by_contra hc0
        nlinarith [mul_pos (neg_pos.2 hneg) (pow_two_pos_of_ne_zero hc0)]
      have hy : Real.sin τ = 1 := by nlinarith
      have hb' : circSecond 1 τ = -(1 / 4) := by norm_num [hb, hφ, hc0, hy]
      simp only [P1, hc0, hb'] at e2
      nlinarith
    · have e3 : circLength 1 τ = 1 := by
        rw [circLength, hb, hz]
        simp [hs]
      simp only [P1, hz, hb, e3] at e1
      have h01 : Real.sin τ = 0 ∨ Real.sin τ = 1 := by
        have : Real.sin τ * (Real.sin τ - 1) = 0 := by linear_combination -e1
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      rw [hφ] at hz
      rcases h01 with h | h <;> rw [h] at hz hs <;> nlinarith
    · have hb0 : 0 ≤ circSecond 1 τ := by
        rw [hb]
        exact mul_nonneg (by linarith) hs0
      have hlt : circPhi 1 τ < 1 := by
        rw [hφ]
        nlinarith [pow_nonneg hs0 3, Real.neg_one_le_cos τ]
      have hc0 : Real.cos τ ≠ 0 := by
        intro hc0
        rw [hφ, hc0] at hpos
        have hy : Real.sin τ = 1 := by nlinarith
        rw [hy] at hpos
        norm_num at hpos
      have : circPhi 1 τ ^ 2 * Real.cos τ ^ 2 < P1 :=
        mul_lt_mul_of_pos_right (by nlinarith) (pow_two_pos_of_ne_zero hc0)
      nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hL) hb0]
  · refine Or.inl ?_
    have hs0 : Real.sin τ ≤ 0 := by
      rcases hτ.1.eq_or_lt with rfl | h
      · simp
      · exact ((sin_sign (by linarith) hτ.2).2 h).le
    have hc := cos_lt_one (show 0 < τ by linarith [hτ.1]) hτ.2
    have hφ1 : -1 < circPhi 1 τ := by
      rw [hφ]
      nlinarith [sq_nonneg (Real.sin τ)]
    have hb0 : circSecond 1 τ ≤ 0 := by
      rw [hb]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hs0
    simp [twistPair]
    rcases eq_or_ne (circSecond 1 τ) 0 with h | h
    · rw [h]
      have hy : Real.sin τ = 0 := by
        rw [hb] at h
        exact (mul_eq_zero.1 h).resolve_left (by linarith)
      have hc' : Real.cos τ = -1 := by
        rcases sq_eq_one_iff.1 (show Real.cos τ ^ 2 = 1 by rw [hy] at hs; linarith) with e | e
        · linarith
        · exact e
      norm_num [hφ, hy, hc']
    · have h' := pow_two_pos_of_ne_zero h
      nlinarith [mul_nonneg (sq_nonneg (circPhi 1 τ)) (sq_nonneg (Real.cos τ)),
        mul_nonneg (neg_nonneg.2 hb0) hL0]

/-- The argument in full turns of a point above or below the real axis. -/
theorem arg_turns_range (z : ℂ) :
    -(1 / 2) < z.arg / (2 * π) ∧ z.arg / (2 * π) ≤ 1 / 2 ∧
      (0 < z.re → |z.arg / (2 * π)| < 1 / 4) ∧ (z.im < 0 → z.arg / (2 * π) < 0) ∧
      (0 < z.im → 0 < z.arg / (2 * π)) := by
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith
  · have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
    rw [abs_div, abs_of_pos (show 0 < 2 * π by positivity), div_lt_iff₀ (by positivity)]
    linarith
  · exact div_neg_of_neg_of_pos (Complex.arg_neg_iff.2 h) (by positivity)
  · refine div_pos ((Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun e => ?_) (by positivity)
    have := (Complex.arg_eq_zero_iff.1 e.symm).2
    linarith

/-- The three branches of the twist of the lower circle are angles of its pair. -/
theorem isAngle_lowerBranches {τ : ℝ} :
    (-twistPair 1 τ ≠ 0 → IsAngle (twistPair 1 τ).re (twistPair 1 τ).im
        (1 / 2 + (-twistPair 1 τ).arg / (2 * π))) ∧
      ((-1 + Complex.I) * twistPair 1 τ ≠ 0 → IsAngle (twistPair 1 τ).re (twistPair 1 τ).im
        (5 / 8 + ((-1 + Complex.I) * twistPair 1 τ).arg / (2 * π))) ∧
      (-Complex.I * twistPair 1 τ ≠ 0 → IsAngle (twistPair 1 τ).re (twistPair 1 τ).im
        (5 / 4 + (-Complex.I * twistPair 1 τ).arg / (2 * π))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (isAngle_arg h).quarter.quarter
    simp only [Complex.neg_re, Complex.neg_im, neg_neg] at this
    convert this using 1
    ring
  · have := ((isAngle_arg h).quarter.quarter.quarter.eighth).smul (show (0 : ℝ) < 1 / 2 by norm_num)
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at this
    convert this using 1 <;> ring
  · have := (isAngle_arg h).quarter
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, neg_zero, zero_mul] at this
    have h1 := this.quarter.quarter.quarter.quarter
    convert h1 using 1 <;> ring

/-- The twist along the lower circle is a continuous angle of its pair, from `3/4` to `5/4`. -/
theorem lowerTwist_spec :
    ContinuousOn lowerTwist (Ioo 0 (2 * π)) ∧
      (∀ τ ∈ Ioo 0 (2 * π), IsAngle (twistPair 1 τ).re (twistPair 1 τ).im (lowerTwist τ)) ∧
      Tendsto lowerTwist (𝓝[>] 0) (𝓝 (3 / 4)) ∧
      Tendsto lowerTwist (𝓝[<] (2 * π)) (𝓝 (5 / 4)) := by
  have hπ := Real.pi_pos
  have hP := continuous_twistPair 1
  have ne : ∀ {z : ℂ}, z ∈ Complex.slitPlane → z ≠ 0 := fun hz => Complex.slitPlane_ne_zero hz
  set q : ℝ → ℝ := fun τ => 5 / 8 + ((-1 + Complex.I) * twistPair 1 τ).arg / (2 * π)
  have hq : ContinuousOn q (Icc (π / 2) π) :=
    continuousOn_const.add (continuousOn_arg_comp (continuous_const.mul hP)
      fun τ hτ => twistPair_lower.2.1 hτ)
  have hj1 : 1 / 2 + (-twistPair 1 (π / 2)).arg / (2 * π) = q (π / 2) := by
    have hb' : circSecond 1 (π / 2) = -(1 / 4) := by norm_num [circSecond, circPhi, discPhi]
    have hl : 0 ≤ circLength 1 (π / 2) := Real.sqrt_nonneg _
    have him : 0 < (twistPair 1 (π / 2)).im := by
      simp [twistPair, hb']
      positivity
    have hre : (twistPair 1 (π / 2)).re = 0 := by simp [twistPair]
    refine IsAngle.unique (isAngle_lowerBranches.1 (ne (twistPair_lower.1 ⟨by linarith, le_rfl⟩)))
      (isAngle_lowerBranches.2.1 (ne (twistPair_lower.2.1 ⟨le_rfl, by linarith⟩))) ?_ ?_
    all_goals
      obtain ⟨a1, a2, -, a4, -⟩ := arg_turns_range (-twistPair 1 (π / 2))
      obtain ⟨b1, b2, -, b4, -⟩ := arg_turns_range ((-1 + Complex.I) * twistPair 1 (π / 2))
      have a4' := a4 (by rw [Complex.neg_im]; linarith)
      have b4' := b4 (by simp [hre]; linarith)
      simp only [q]
      linarith
  have hj2 : q π = 5 / 4 + (-Complex.I * twistPair 1 π).arg / (2 * π) := by
    refine IsAngle.unique (isAngle_lowerBranches.2.1 (ne (twistPair_lower.2.1
      ⟨by linarith, le_rfl⟩))) (isAngle_lowerBranches.2.2 (ne (twistPair_lower.2.2
      ⟨le_rfl, by linarith⟩))) ?_ ?_
    all_goals
      obtain ⟨b1, b2, -, -, b5⟩ := arg_turns_range ((-1 + Complex.I) * twistPair 1 π)
      obtain ⟨c1, c2, c3, -, -⟩ := arg_turns_range (-Complex.I * twistPair 1 π)
      have b5' := b5 (by simp [twistPair, circSecond, circPhi, discPhi]; norm_num)
      have c3' := abs_lt.1 (c3 (by simp [twistPair, circSecond, circPhi, discPhi]))
      simp only [q]
      linarith [c3'.1, c3'.2]
  refine ⟨?_, fun τ hτ => ?_, ?_, ?_⟩
  · refine continuousOn_glue ?_ (continuousOn_const.add
      (continuousOn_arg_comp (continuous_const.mul hP) fun τ hτ => twistPair_lower.2.2 hτ)) ?_
    · have := continuousOn_glue (a := (0 : ℝ)) (b := π / 2) (c := 2 * π)
        (f := fun τ => 1 / 2 + (-twistPair 1 τ).arg / (2 * π))
        (continuousOn_const.add (continuousOn_arg_comp hP.neg fun τ hτ => twistPair_lower.1 hτ))
        (g := fun τ => if τ ≤ π then q τ else q π) ?_ ?_
      · refine (this.mono fun τ hτ => ⟨hτ.1, by linarith [hτ.2]⟩).congr fun τ hτ => ?_
        simp only
        rw [if_pos hτ.2]
      · refine ContinuousOn.if (fun t ht => ?_) ?_ ?_
        · have : t = π := by simpa using frontier_le_subset_eq continuous_id continuous_const ht.2
          rw [this]
        · refine hq.mono ?_
          rintro t ⟨ht, ht'⟩
          rw [show closure {t : ℝ | t ≤ π} = Iic π from closure_Iic π] at ht'
          exact ⟨ht.1, ht'⟩
        · exact continuousOn_const
      · rw [if_pos (by linarith)]
        exact hj1
    · rw [if_neg (by linarith)]
      exact hj2
  · obtain ⟨h0, h2π⟩ := hτ
    rw [lowerTwist]
    split_ifs with ha hb
    · exact isAngle_lowerBranches.1 (ne (twistPair_lower.1 ⟨h0, hb⟩))
    · exact isAngle_lowerBranches.2.1 (ne (twistPair_lower.2.1 ⟨(not_le.1 hb).le, ha⟩))
    · exact isAngle_lowerBranches.2.2 (ne (twistPair_lower.2.2 ⟨(not_le.1 ha).le, h2π⟩))
  · have h := tendsto_arg_turns (l := 𝓝[>] (0 : ℝ)) (f := fun τ => -twistPair 1 τ)
      (g := fun τ => -twistQuot 1 τ) (c := Real.sin) ?_
      ((tendsto_twistQuot Real.cos_zero).mono_left nhdsWithin_le_nhds).neg
      (Or.inr (by simp))
    · rw [(arg_turns_imag (z := -(((-1 : ℝ) : ℂ) * Complex.I)) (by simp)).1 (by simp)] at h
      have h' := h.const_add (1 / 2 : ℝ)
      rw [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at h'
      refine h'.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < π / 2 by linarith)] with τ hτ
      rw [lowerTwist, if_pos (by linarith [hτ.2]), if_pos hτ.2]
    filter_upwards [Ioo_mem_nhdsGT hπ,
      (tendsto_halfTan Real.cos_zero).2.filter_mono nhdsWithin_le_nhds] with τ hτ hτ'
    exact ⟨Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2,
      by rw [twistPair_eq_mul (by norm_num) hτ', mul_neg]⟩
  · have h := tendsto_arg_turns (l := 𝓝[<] (2 * π)) (f := fun τ => -Complex.I * twistPair 1 τ)
      (g := fun τ => Complex.I * twistQuot 1 τ) (c := fun τ => -Real.sin τ) ?_
      (((tendsto_twistQuot Real.cos_two_pi).mono_left nhdsWithin_le_nhds).const_mul
        Complex.I)
      (Or.inl (by simp))
    · rw [show (Complex.I * (((-1 : ℝ) : ℂ) * Complex.I)) = 1 by
        push_cast; linear_combination -Complex.I_mul_I, Complex.arg_one, zero_div] at h
      have h' := h.const_add (5 / 4 : ℝ)
      rw [add_zero] at h'
      refine h'.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show π < 2 * π by linarith)] with τ hτ
      rw [lowerTwist, if_neg (not_le.2 hτ.1)]
    filter_upwards [Ioo_mem_nhdsLT (show π < 2 * π by linarith),
      (tendsto_halfTan Real.cos_two_pi).2.filter_mono nhdsWithin_le_nhds] with τ hτ hτ'
    refine ⟨neg_pos.2 ((sin_sign (by linarith [hτ.1]) hτ.2).2 hτ.1), ?_⟩
    rw [twistPair_eq_mul (by norm_num) hτ', Complex.ofReal_neg]
    ring

end Kuperberg.SphereCircle
