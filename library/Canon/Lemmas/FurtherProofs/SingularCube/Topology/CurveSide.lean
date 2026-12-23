/-
The side of a closed plane curve on which a point lies: it changes along a segment that crosses
the curve once.
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The two sides of a closed plane curve

For a closed curve `z` of the complex plane and a point `a` off the curve, the quotient
`(z t - a) / (z s - a)` has a continuous square root in `t` with the value `1` at `s`.  After one
period its value is `1` or `-1`, the parity of the number of turns of the curve around `a`.  This
sign does not change along a segment that misses the curve, and it changes along a segment that
the curve crosses once.

## Main results

* `FurtherProofs.SingularCube.curveRoot`: the square root.
* `FurtherProofs.SingularCube.curveRoot_eq_of_disjoint`: the sign along a segment that misses the
  curve.
* `FurtherProofs.SingularCube.curveRoot_eq_neg_of_cross`: the sign along a segment that the curve
  crosses once.
-/

open Set Filter Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The square root of `(z t - a) / (z s - a)` that is continuous in `t` and `1` at `s`. -/
def curveRoot (z : ℝ → ℂ) (a : ℂ) (s t : ℝ) : ℂ :=
  Complex.exp ((∫ u in s..t, deriv z u / (z u - a)) / 2)

variable {z : ℝ → ℂ} {a b : ℂ} {T s : ℝ}

/-- The logarithmic derivative of a smooth curve off a point is continuous. -/
theorem continuous_logDeriv (hz : ContDiff ℝ 1 z) (ha : ∀ t, z t ≠ a) :
    Continuous fun u => deriv z u / (z u - a) :=
  (hz.continuous_deriv le_rfl).div (hz.continuous.sub continuous_const) fun t =>
    sub_ne_zero.2 (ha t)

/-- The derivative of the square root. -/
theorem hasDerivAt_curveRoot (hz : ContDiff ℝ 1 z) (ha : ∀ t, z t ≠ a) (s t : ℝ) :
    HasDerivAt (curveRoot z a s) (deriv z t / (z t - a) / 2 * curveRoot z a s t) t := by
  have h := ((continuous_logDeriv hz ha).integral_hasStrictDerivAt s t).hasDerivAt.div_const 2
  have h2 := (Complex.hasDerivAt_exp _).comp t h
  rw [mul_comm] at h2
  exact h2

/-- The square root is `1` at the first parameter. -/
theorem curveRoot_self (s : ℝ) : curveRoot z a s s = 1 := by simp [curveRoot]

/-- The square root does not vanish. -/
theorem curveRoot_ne_zero (s t : ℝ) : curveRoot z a s t ≠ 0 := Complex.exp_ne_zero _

/-- The square of the square root. -/
theorem sq_curveRoot (hz : ContDiff ℝ 1 z) (ha : ∀ t, z t ≠ a) (s t : ℝ) :
    curveRoot z a s t ^ 2 = (z t - a) / (z s - a) := by
  have hd : ∀ t, HasDerivAt (fun t => curveRoot z a s t ^ 2 / (z t - a)) 0 t := by
    intro t
    have h1 := (hasDerivAt_curveRoot hz ha s t).pow 2
    have h2 := ((hz.differentiable one_ne_zero).differentiableAt (x := t)).hasDerivAt.sub_const a
    refine (h1.div h2 (sub_ne_zero.2 (ha t))).congr_deriv ?_
    have := sub_ne_zero.2 (ha t)
    rw [Pi.pow_apply]
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s
  rw [curveRoot_self, one_pow, div_eq_div_iff (sub_ne_zero.2 (ha t)) (sub_ne_zero.2 (ha s)),
    one_mul] at h
  rw [eq_div_iff (sub_ne_zero.2 (ha s)), h]

/-- After one period the square root of a closed curve is `1` or `-1`. -/
theorem curveRoot_period (hz : ContDiff ℝ 1 z) (ha : ∀ t, z t ≠ a) (hT : Function.Periodic z T)
    (s : ℝ) : curveRoot z a s (s + T) = 1 ∨ curveRoot z a s (s + T) = -1 := by
  rw [← sq_eq_one_iff, sq_curveRoot hz ha, hT, div_self (sub_ne_zero.2 (ha s))]

/-- The value after one period does not depend on the first parameter. -/
theorem curveRoot_period_eq (hT : Function.Periodic z T) (s s' : ℝ) :
    curveRoot z a s (s + T) = curveRoot z a s' (s' + T) := by
  have h : Function.Periodic (fun u => deriv z u / (z u - a)) T := fun u => by
    dsimp only
    rw [hT u, ← deriv_comp_add_const, show (fun x => z (x + T)) = z from funext hT]
  rw [curveRoot, curveRoot, h.intervalIntegral_add_eq s s']

/-- Where the quotient of the differences to `a` and `b` is not positive the point lies on the
segment. -/
theorem mem_segment_of_div {w : ℂ} (hb : w ≠ b) {r : ℝ} (hr : 0 ≤ r)
    (h : (w - a) / (w - b) = -(r : ℂ)) : w ∈ segment ℝ a b := by
  rw [div_eq_iff (sub_ne_zero.2 hb)] at h
  have hr1 : (1 + r : ℝ) ≠ 0 := by positivity
  have hr2 : (1 + r : ℂ) ≠ 0 := by exact_mod_cast hr1
  refine ⟨(1 + r)⁻¹, r / (1 + r), by positivity, by positivity, by field_simp, ?_⟩
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  linear_combination -h

/-- **A segment that misses the curve.**  Its ends lie on the same side. -/
theorem curveRoot_eq_of_disjoint (hz : ContDiff ℝ 1 z) (hT : Function.Periodic z T)
    (h : ∀ t, z t ∉ segment ℝ a b) (s : ℝ) :
    curveRoot z a s (s + T) = curveRoot z b s (s + T) := by
  have ha : ∀ t, z t ≠ a := fun t e => h t (e ▸ left_mem_segment ℝ a b)
  have hb : ∀ t, z t ≠ b := fun t e => h t (e ▸ right_mem_segment ℝ a b)
  let q : ℝ → ℂ := fun t => (z t - a) / (z t - b)
  have hq0 : ∀ t, q t ≠ 0 := fun t => div_ne_zero (sub_ne_zero.2 (ha t)) (sub_ne_zero.2 (hb t))
  have hq : ∀ t, q t ∈ Complex.slitPlane := by
    intro t
    by_contra hn
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
    refine h t (mem_segment_of_div (hb t) (neg_nonneg.2 hn.1) ?_)
    exact Complex.ext (by simp [q]) (by simpa [q] using hn.2)
  have hqc : Continuous q :=
    (hz.continuous.sub continuous_const).div (hz.continuous.sub continuous_const)
      fun t => sub_ne_zero.2 (hb t)
  let r : ℝ → ℂ := fun t => Complex.exp (Complex.log (q t) / 2)
  have hr : ∀ t, r t ^ 2 = q t := fun t => by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (hq0 t)]
  have hrc : Continuous r := Complex.continuous_exp.comp ((hqc.clog hq).div_const 2)
  have hr0 : ∀ t, r t ≠ 0 := fun t => Complex.exp_ne_zero _
  have hc : ∀ c, (∀ t, z t ≠ c) → Continuous (curveRoot z c s) := fun c hc =>
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_curveRoot hz hc s t).continuousAt
  have key := isPreconnected_univ.eq_of_sq_eq (f := fun t => curveRoot z a s t * r s)
    (g := fun t => curveRoot z b s t * r t) ((hc a ha).mul continuous_const).continuousOn
    ((hc b hb).mul hrc).continuousOn (fun t _ => by
      simp only [Pi.pow_apply, mul_pow, sq_curveRoot hz ha, sq_curveRoot hz hb, hr, q]
      have h1 := sub_ne_zero.2 (ha s)
      have h2 := sub_ne_zero.2 (hb s)
      have h3 := sub_ne_zero.2 (hb t)
      field_simp)
    (fun {t} _ => mul_ne_zero (curveRoot_ne_zero s t) (hr0 t)) (mem_univ s)
    (by simp only [curveRoot_self]) (mem_univ (s + T))
  have he : r (s + T) = r s := by simp only [r, q, hT s]
  dsimp only at key
  rw [he] at key
  exact mul_right_cancel₀ (hr0 s) key

/-- A function that rises through zero at both ends of an interval has a zero inside. -/
theorem exists_zero_of_deriv_pos {h : ℝ → ℝ} (hc : Continuous h) {e : ℝ} (hse : s < e)
    (h0 : h s = 0) (h1 : h e = 0) (hd0 : 0 < deriv h s) (hd1 : 0 < deriv h e) :
    ∃ t ∈ Ioo s e, h t = 0 := by
  have hm : s < (s + e) / 2 ∧ (s + e) / 2 < e := ⟨by linarith, by linarith⟩
  obtain ⟨t₁, ht₁, hs₁⟩ := (((eventually_nhdsWithin_sign_eq_of_deriv_pos hd0 h0).filter_mono
    (nhdsWithin_le_nhds (s := Ioi s))).and (Ioo_mem_nhdsGT hm.1)).exists
  obtain ⟨t₂, ht₂, hs₂⟩ := (((eventually_nhdsWithin_sign_eq_of_deriv_pos hd1 h1).filter_mono
    (nhdsWithin_le_nhds (s := Iio e))).and (Ioo_mem_nhdsLT hm.2)).exists
  rw [sign_pos (sub_pos.2 hs₁.1), sign_eq_one_iff] at ht₁
  rw [sign_neg (sub_neg.2 hs₂.2), sign_eq_neg_one_iff] at ht₂
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (hs₁.2.trans hs₂.1).le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (h t₂) (h t₁) from ⟨ht₂.le, ht₁.le⟩)
  exact ⟨t, ⟨hs₁.1.trans_le ht.1, ht.2.trans_lt hs₂.2⟩, hz⟩

/-- **A segment that crosses the curve once.**  Its ends lie on different sides. -/
theorem curveRoot_eq_neg_of_cross (hz : ContDiff ℝ 1 z) (hT : Function.Periodic z T) (hT0 : 0 < T)
    (ha : ∀ t, z t ≠ a) (hb : ∀ t, z t ≠ b) (hs : z s ∈ segment ℝ a b)
    (h : ∀ t ∈ Ioo s (s + T), z t ∉ segment ℝ a b) (hd : (deriv z s / (b - a)).im ≠ 0) :
    curveRoot z a s (s + T) = -curveRoot z b s (s + T) := by
  have hd' : deriv z (s + T) = deriv z s := by
    rw [← deriv_comp_add_const, show (fun x => z (x + T)) = z from funext hT]
  obtain ⟨l, m, hl, hm, hlm, he⟩ := hs
  have hba : b - a ≠ 0 := fun h0 => hd (by rw [h0, div_zero, Complex.zero_im])
  have ea : z s - a = m * (b - a) := by
    rw [← he, Complex.real_smul, Complex.real_smul, show l = 1 - m by linarith]
    push_cast
    ring
  have eb : z s - b = -(l * (b - a)) := by
    rw [← he, Complex.real_smul, Complex.real_smul, show m = 1 - l by linarith]
    push_cast
    ring
  have hm0 : 0 < m := hm.lt_of_ne fun h0 => ha s (sub_eq_zero.1 (by rw [ea, ← h0]; simp))
  have hl0 : 0 < l := hl.lt_of_ne fun h0 => hb s (sub_eq_zero.1 (by rw [eb, ← h0]; simp))
  let g : ℝ → ℂ := fun t => deriv z t / (z t - a) - deriv z t / (z t - b)
  let H : ℝ → ℂ := fun t => curveRoot z a s t / curveRoot z b s t
  have hH : ∀ t, HasDerivAt H (g t / 2 * H t) t := by
    intro t
    refine ((hasDerivAt_curveRoot hz ha s t).div (hasDerivAt_curveRoot hz hb s t)
      (curveRoot_ne_zero s t)).congr_deriv ?_
    have h1 := curveRoot_ne_zero (z := z) (a := b) s t
    simp only [g, H]
    field_simp
  have hHs : H s = 1 := by simp only [H, curveRoot_self, div_one]
  have hg : (g s).im ≠ 0 := by
    have e : g s = ((m⁻¹ + l⁻¹ : ℝ) : ℂ) * (deriv z s / (b - a)) := by
      have h1 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      have h2 : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
      simp only [g]
      rw [ea, eb]
      push_cast
      field_simp
      ring
    rw [e, Complex.im_ofReal_mul]
    exact mul_ne_zero (by positivity) hd
  have hgT : g (s + T) = g s := by simp only [g, hd', hT s]
  by_contra hne
  have hHT : H (s + T) = 1 := by
    have h1 := curveRoot_period hz ha hT s
    have h2 := curveRoot_period hz hb hT s
    simp only [H]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hne ⊢ <;>
      first | exact div_self (by norm_num) | exact absurd (by norm_num) hne
  let k : ℝ → ℝ := fun t => (g s).im * (H t).im
  have hk : ∀ t, HasDerivAt k ((g s).im * (g t / 2 * H t).im) t := fun t =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hH t)).const_mul _
  have hpos : 0 < (g s).im * (g s / 2 * 1).im := by
    have e : (g s / 2 * 1).im = (g s).im / 2 := by
      rw [mul_one, ← Complex.ofReal_ofNat, Complex.div_ofReal_im]
    rw [e, ← mul_div_assoc]
    exact half_pos (mul_self_pos.2 hg)
  obtain ⟨t, ht, hkt⟩ := exists_zero_of_deriv_pos (h := k)
    (continuous_iff_continuousAt.2 fun t => (hk t).continuousAt) (lt_add_of_pos_right s hT0)
    (by simp [k, hHs]) (by simp [k, hHT]) (by rw [(hk s).deriv, hHs]; exact hpos)
    (by rw [(hk (s + T)).deriv, hHT, hgT]; exact hpos)
  have him : (H t).im = 0 := (mul_eq_zero.1 hkt).resolve_left hg
  refine h t ht (mem_segment_of_div (hb t) (r := m / l * (H t).re ^ 2) (by positivity) ?_)
  have hH2 : H t ^ 2 = ((H t).re ^ 2 : ℝ) := by
    conv_lhs => rw [← Complex.re_add_im (H t), him]
    push_cast
    ring
  have h1 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have h2 : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  have h3 := sub_ne_zero.2 (hb t)
  have h4 : H t ^ 2 = (z t - a) / (z t - b) * (-(l / m)) := by
    simp only [H, div_pow, sq_curveRoot hz ha, sq_curveRoot hz hb, ea, eb]
    field_simp
  push_cast at hH2 ⊢
  rw [← hH2, h4]
  field_simp

end FurtherProofs.SingularCube
