/-
The growth of solutions on the ends of a cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathPlancherel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathWeights

/-!
# The growth of solutions

Let `v` solve `v' + D v + B(t) v = f`, where `D` is a diagonal operator and the bounded operators
`B(t)` tend to `B₀` as the time tends to minus infinity.  If `v` grows at most like `exp (-μ t)` and
`f` at most like `exp (-μ₀ t)` for some `μ₀ < μ`, and no eigenvalue of `D + B₀` has its real part
between `μ₀` and `μ`, then `v` grows almost as slowly as `f`.  The same holds late.

## Main results

* `FurtherProofs.InstantonKnot.isBigO_exp_atBot`: the growth early.
* `FurtherProofs.InstantonKnot.isBigO_exp_atTop`: the growth late.
-/

open Asymptotics Filter MeasureTheory Set
open FarTopology.InstantonClosed.Cylinder
open scoped RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι S H : Type*} [Countable ι] [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  {i A : S →ₗ[ℝ] H} {e : ι → S} (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) = lam k • b k)
  {B₀ : H →L[ℝ] H} {B : ℝ → H →L[ℝ] H} {f v : ℝ → H} {c m : ℝ}
include hie hAe

/-- The lower bound on paths with compact support for weak solutions. -/
theorem IsClear.mul_integral_le_of_isWeak (h : IsClear b lam B₀ c)
    (hs : IsWeak i A (fun _ => B₀) f v) (hf : Continuous f) (hv : Continuous v)
    (hvs : HasCompactSupport v) : c ^ 2 * ∫ t, ‖v t‖ ^ 2 ≤ ∫ t, ‖f t‖ ^ 2 := by
  refine h.mul_integral_norm_sq_le ?_ hf hv hvs
  simpa only [zero_sub, _root_.neg_apply, ← sub_eq_add_neg] using
    (hs.change fun _ => 0).isSolution hie hAe

/-- The mean of a solution over a time far out, in one step from the weight `m` to a smaller one. -/
private theorem exists_integral_le (h : IsClear b lam (B₀ - m • ContinuousLinearMap.id ℝ H) c)
    (hc : 0 < c) (hs : IsWeak i A B f v) (hf : Continuous f) (hv : Continuous v)
    (hB : Continuous B) {R : ℝ} (hR : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 4)
    (hvi : IntegrableOn (fun t => (Real.exp (m * t) * ‖v t‖) ^ 2) (Iic (-R)))
    (hfi : IntegrableOn (fun t => (Real.exp ((m - c / 4) * t) * ‖f t‖) ^ 2) (Iic (-R))) :
    ∃ K, ∀ t ≤ -R - 2, ∫ s in (t - 1)..(t + 1), (Real.exp (m * s) * ‖v s‖) ^ 2 ≤
      K * Real.exp (c / 2 * t) := by
  set K₀ := 4 * ∫ t in Iic (-R),
    (Real.exp (-(c / 4) * R) * (Real.exp ((m - c / 4) * t) * ‖f t‖)) ^ 2
  set K₁ := 64 * Real.exp (c / 2) * ∫ t in Iic (-R), (Real.exp (m * t) * ‖v t‖) ^ 2
  refine ⟨8 / c ^ 2 * (K₀ + K₁) * Real.exp (c / 2 * (R + 1)), fun t₀ ht₀ => ?_⟩
  set ε := Real.exp (-(c / 4) * (-R - t₀ - 1))
  have hε : 0 < ε := Real.exp_pos _
  set N := max (-R - t₀ + 1) ε⁻¹
  obtain ⟨φ, hφ, hφs, hφ0, hφ1, hφe, hφ', hφN⟩ := exists_weight (a := c / 4) (ε := ε) (N := N)
    (by positivity) hε (lt_max_of_lt_right (inv_pos.2 hε)) (by
      rw [← inv_mul_cancel₀ hε.ne']
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
  have hφd (s : ℝ) : HasDerivAt φ (deriv φ s) s := (hφ.differentiable one_ne_zero s).hasDerivAt
  have hφc : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hφc' := hφ.continuous
  set χ : ℝ → ℝ := fun t => φ (-R - t) * Real.exp (m * t)
  have hχ (t : ℝ) : HasDerivAt χ (-deriv φ (-R - t) * Real.exp (m * t) + m * χ t) t :=
    (((hφd (-R - t)).comp_const_sub (-R) t).mul ((hasDerivAt_id t).const_mul m).exp).congr_deriv
      (by simp [χ]; ring)
  have hχs : HasCompactSupport χ := (hφs.comp_homeomorph (Homeomorph.subLeft (-R))).mul_right
  have hw := (hs.timeSmul hχ).change fun _ => B₀ - m • ContinuousLinearMap.id ℝ H
  have h1 := h.mul_integral_le_of_isWeak hie hAe hw (by fun_prop) (by fun_prop) hχs.smul_right
  have h2 (t : ℝ) : χ t • f t + (-deriv φ (-R - t) * Real.exp (m * t) + m * χ t) • v t +
      (B₀ - m • ContinuousLinearMap.id ℝ H - B t) (χ t • v t) =
        χ t • f t - (deriv φ (-R - t) * Real.exp (m * t)) • v t - (B t - B₀) (χ t • v t) := by
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
    module
  simp only [h2] at h1
  set U : ℝ → ℝ := fun t => (Real.exp (-(c / 4) * R) * (Real.exp ((m - c / 4) * t) * ‖f t‖)) ^ 2
  set V : ℝ → ℝ := fun t => (Real.exp (m * t) * ‖v t‖) ^ 2
  have h3 (t : ℝ) : ‖χ t • f t - (deriv φ (-R - t) * Real.exp (m * t)) • v t -
      (B t - B₀) (χ t • v t)‖ ^ 2 ≤ c ^ 2 / 2 * ‖χ t • v t‖ ^ 2 +
        (Iic (-R)).indicator (fun t => 4 * U t + 64 * Real.exp (c / 2) * V t) t := by
    obtain ht | ht := lt_or_ge (-R) t
    · have e1 : φ (-R - t) = 0 := hφ1 _ (by linarith)
      have e2 : deriv φ (-R - t) = 0 :=
        (IsLocalMin.deriv_eq_zero (.of_forall fun s => e1.trans_le (hφ0 s)))
      simp [χ, e1, e2, indicator_of_notMem (notMem_Iic.2 ht)]
    · rw [indicator_of_mem (mem_Iic.2 ht)]
      have e0 : 0 ≤ χ t := mul_nonneg (hφ0 _) (Real.exp_pos _).le
      have e1 : ‖χ t • f t‖ ≤
          Real.exp (-(c / 4) * R) * (Real.exp ((m - c / 4) * t) * ‖f t‖) := by
        rw [norm_smul, Real.norm_of_nonneg e0, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hφe _)
          (Real.exp_pos _).le).trans_eq ?_) (norm_nonneg _)
        rw [← Real.exp_add]
        ring_nf
      have e2 : ‖(deriv φ (-R - t) * Real.exp (m * t)) • v t‖ ≤
          c / 4 * ‖χ t • v t‖ + 4 * Real.exp (c / 4) * (Real.exp (m * t) * ‖v t‖) := by
        rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg e0, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hφ' _)
          (Real.exp_pos _).le) (norm_nonneg _)).trans_eq ?_
        simp only [χ]
        ring
      have e3 : ‖(B t - B₀) (χ t • v t)‖ ≤ c / 4 * ‖χ t • v t‖ :=
        ((B t - B₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))
      have e4 : Real.exp (c / 2) = Real.exp (c / 4) ^ 2 := by
        rw [← Real.exp_nat_mul]
        ring_nf
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add e1 e2)) e3)) 2).trans ?_
      simp only [U, V, e4]
      generalize Real.exp (-(c / 4) * R) * (Real.exp ((m - c / 4) * t) * ‖f t‖) = x
      generalize Real.exp (m * t) * ‖v t‖ = y
      nlinarith [sq_nonneg (x + 4 * Real.exp (c / 4) * y - c / 2 * ‖χ t • v t‖),
        sq_nonneg (x - 4 * Real.exp (c / 4) * y)]
  have hwi : Integrable fun t => ‖χ t • v t‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hχs.smul_right.comp_left (g := fun x : H => ‖x‖ ^ 2) (by simp)
  have hUi : IntegrableOn U (Iic (-R)) := by
    simp only [U, mul_pow (Real.exp (-(c / 4) * R))]
    exact hfi.const_mul _
  have h4 : ∫ t in (t₀ - 1)..(t₀ + 1), V t ≤ (2 * ε) ^ 2 * ∫ t, ‖χ t • v t‖ ^ 2 := by
    rw [← integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
      (hwi.const_mul _).integrableOn measurableSet_Ioc fun t ht => ?_).trans
        (setIntegral_le_integral (hwi.const_mul _) (ae_of_all _ fun t => by positivity))
    have e1 := hφN (-R - t) ⟨by linarith [ht.2], (by linarith [ht.1] : _ ≤ _).trans
      (le_max_left _ _)⟩ (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (by linarith [ht.2])
        (by linarith)))
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at e1
    rw [← mul_pow, norm_smul, norm_mul, Real.norm_of_nonneg (hφ0 _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have e2 := mul_le_mul_of_nonneg_right e1
      (show 0 ≤ Real.exp (m * t) * ‖v t‖ by positivity)
    linarith
  have hUV : IntegrableOn (fun t => 4 * U t + 64 * Real.exp (c / 2) * V t) (Iic (-R)) :=
    (hUi.const_mul _).add (hvi.const_mul _)
  have h5 : ∫ t, ‖χ t • f t - (deriv φ (-R - t) * Real.exp (m * t)) • v t -
      (B t - B₀) (χ t • v t)‖ ^ 2 ≤ c ^ 2 / 2 * (∫ t, ‖χ t • v t‖ ^ 2) + (K₀ + K₁) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) ((hwi.const_mul _).add
      (hUV.integrable_indicator measurableSet_Iic)) (ae_of_all _ h3)).trans_eq ?_
    rw [integral_add' (hwi.const_mul _) (hUV.integrable_indicator measurableSet_Iic),
      integral_const_mul, integral_indicator measurableSet_Iic,
      integral_add (hUi.const_mul _) (hvi.const_mul _), integral_const_mul, integral_const_mul]
  have h6 : ε ^ 2 = Real.exp (c / 2 * (R + 1)) * Real.exp (c / 2 * t₀) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  have h7 : ∫ t, ‖χ t • v t‖ ^ 2 ≤ 2 / c ^ 2 * (K₀ + K₁) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [h1.trans h5]
  refine (h4.trans (mul_le_mul_of_nonneg_left h7 (by positivity))).trans_eq ?_
  rw [mul_pow, h6]
  ring

omit hie hAe [Countable ι] [CompleteSpace H] in
/-- The lower bound may be made smaller. -/
theorem IsClear.mono {d : ℝ} (h : IsClear b lam B₀ c) (hd : 0 ≤ d) (hdc : d ≤ c) :
    IsClear b lam B₀ d := fun ω x y p q hx hy =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hdc 2) (by positivity)).trans (h ω x y p q hx hy)

omit [Countable ι] [InnerProductSpace ℝ H] [CompleteSpace H] hie hAe in
private theorem integrableOn_exp_mul {μ : ℝ} (hf : Continuous f)
    (h : f =O[atBot] fun t => Real.exp (-μ * t)) (hμ : μ < m) (R : ℝ) :
    IntegrableOn (fun t => (Real.exp (m * t) * ‖f t‖) ^ 2) (Iic R) := by
  have h1 : (fun t => (Real.exp (m * t) * ‖f t‖) ^ 2) =O[atBot]
      fun t => Real.exp (2 * (m - μ) * t) := by
    refine (((isBigO_refl (fun t => Real.exp (m * t)) atBot).mul h.norm_left).pow 2).congr_right
      fun t => ?_
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    ring_nf
  exact (Continuous.locallyIntegrable (by fun_prop)).locallyIntegrableOn _
    |>.integrableOn_of_isBigO_atBot h1
      ⟨Iic 0, Iic_mem_atBot 0, integrableOn_exp_mul_Iic (by linarith) 0⟩

/-- One step from a growth to a smaller one. -/
private theorem isBigO_exp_step {μ₀ μ μ' : ℝ}
    (h : IsClear b lam (B₀ - m • ContinuousLinearMap.id ℝ H) c) (hs : IsWeak i A B f v)
    (hf : Continuous f) (hv : Continuous v) (hB : Continuous B) (hB₀ : Tendsto B atBot (𝓝 B₀))
    (hf₀ : f =O[atBot] fun t => Real.exp (-μ₀ * t)) (hv₁ : v =O[atBot] fun t => Real.exp (-μ * t))
    (hμ : μ < m) (hμ₀ : μ₀ < μ') (hμ' : μ' < m) (hc : m - μ' ≤ c / 4) :
    v =O[atBot] fun t => Real.exp (-μ' * t) := by
  have hc0 : 0 < 4 * (m - μ') := by linarith
  have h' := h.mono hc0.le (by linarith)
  obtain ⟨R, hR⟩ := eventually_atBot.1 ((tendsto_iff_norm_sub_tendsto_zero.1
    hB₀).eventually_le_const (show 0 < 4 * (m - μ') / 4 by linarith))
  set M := ‖B₀‖ + (m - μ')
  have hM (t : ℝ) (ht : t ≤ R) : ‖B t‖ ≤ M := by
    have h1 := norm_add_le B₀ (B t - B₀)
    rw [add_sub_cancel] at h1
    linarith [hR t ht]
  obtain ⟨K, hK⟩ := exists_integral_le hie hAe h' hc0 hs hf hv hB (R := -R) (by simpa using hR)
    (integrableOn_exp_mul hv hv₁ hμ _) (integrableOn_exp_mul hf hf₀ (by linarith) _)
  obtain ⟨C, hC0, hC⟩ := hf₀.exists_nonneg
  obtain ⟨R', hR'⟩ := eventually_atBot.1 hC.bound
  have hsol : IsSolution b lam (fun t => f t - B t (v t)) v := by
    simpa only [zero_sub, _root_.neg_apply, ← sub_eq_add_neg] using
      (hs.change fun _ => 0).isSolution hie hAe
  refine IsBigO.of_norm_left (IsBigO.of_pow two_ne_zero (.of_bound
    ((2 + 2 * M ^ 2) * Real.exp (2 * |m|) * K + 4 * C ^ 2 * Real.exp (2 * |μ'|)) ?_))
  filter_upwards [eventually_le_atBot (R - 2), eventually_le_atBot (R' - 1),
    eventually_le_atBot (-1)] with t₀ h1 h2 h3
  rw [Pi.pow_apply, Pi.pow_apply, norm_pow, norm_norm, norm_pow, Real.norm_of_nonneg
    (Real.exp_pos _).le]
  refine (norm_sq_le_integral hsol (by fun_prop) hv t₀).trans ?_
  have h4 (s : ℝ) (hs : s ∈ Icc (t₀ - 1) (t₀ + 1)) : 2 * ‖v s‖ ^ 2 + ‖f s - B s (v s)‖ ^ 2 ≤
      (2 + 2 * M ^ 2) * Real.exp (2 * |m|) * Real.exp (-m * t₀) ^ 2 *
        (Real.exp (m * s) * ‖v s‖) ^ 2 +
          2 * C ^ 2 * Real.exp (2 * |μ'|) * Real.exp (-μ' * t₀) ^ 2 := by
    have hm : |m * (s - t₀)| ≤ |m| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg m)
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hm' : |μ' * (s - t₀)| ≤ |μ'| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg μ')
        (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have e1 : ‖f s‖ ≤ C * (Real.exp |μ'| * Real.exp (-μ' * t₀)) := by
      refine (hR' s (by linarith [hs.2])).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e2 := mul_nonneg (sub_pos.2 hμ₀).le (show 0 ≤ -s by linarith [hs.2])
      linarith [(abs_le.1 hm').1]
    have e3 : ‖v s‖ ≤ Real.exp |m| * Real.exp (-m * t₀) * (Real.exp (m * s) * ‖v s‖) := by
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (by linarith [(abs_le.1 hm).1]))
    have e4 : ‖f s - B s (v s)‖ ≤ ‖f s‖ + M * ‖v s‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (((B s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hM s (by linarith [hs.2])) (norm_nonneg _))))
    have e5 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    have e6 := pow_le_pow_left₀ (norm_nonneg _) e3 2
    have e7 := pow_le_pow_left₀ (norm_nonneg _) e4 2
    have e8 (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e8, e8]
    nlinarith [sq_nonneg (‖f s‖ - M * ‖v s‖), mul_le_mul_of_nonneg_left e6
      (show 0 ≤ 2 + 2 * M ^ 2 by positivity)]
  refine (intervalIntegral.integral_mono_on (by linarith)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h4).trans ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hK t₀ (by simpa using h1)) (by positivity))
    le_rfl).trans_eq ?_
  have e9 : Real.exp (-m * t₀) ^ 2 * Real.exp (4 * (m - μ') / 2 * t₀) =
      Real.exp (-μ' * t₀) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [← e9, smul_eq_mul]
  ring

/-- **The growth of a solution early.**  It is almost as slow as that of the right hand side, if no
eigenvalue lies between the two rates. -/
theorem isBigO_exp_atBot {μ₀ μ₁ μ μ' : ℝ} (hc : 0 < c)
    (h : ∀ m ∈ Icc μ₀ μ₁, IsClear b lam (B₀ - m • ContinuousLinearMap.id ℝ H) c)
    (hs : IsWeak i A B f v) (hf : Continuous f) (hv : Continuous v) (hB : Continuous B)
    (hB₀ : Tendsto B atBot (𝓝 B₀)) (hf₀ : f =O[atBot] fun t => Real.exp (-μ₀ * t))
    (hv₁ : v =O[atBot] fun t => Real.exp (-μ * t)) (hμ : μ < μ₁) (hμ' : μ₀ < μ') :
    v =O[atBot] fun t => Real.exp (-μ' * t) := by
  have hle {μ' : ℝ} (h : μ ≤ μ') : v =O[atBot] fun t => Real.exp (-μ' * t) := by
    refine hv₁.trans (.of_bound 1 ?_)
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (neg_le_neg h) ht)
  have key (n : ℕ) : ∀ μ', μ₀ < μ' → μ ≤ μ' + n * (c / 8) →
      v =O[atBot] fun t => Real.exp (-μ' * t) := by
    induction n with
    | zero => exact fun μ' _ h1 => hle (by simpa using h1)
    | succ n ih =>
      intro μ' hμ' h1
      obtain h2 | h2 := le_or_gt μ μ'
      · exact hle h2
      have h3 : v =O[atBot] fun t => Real.exp (-min (μ' + c / 8) μ * t) := by
        obtain h4 | h4 := min_choice (μ' + c / 8) μ
        · rw [h4]
          refine ih _ (by linarith) ?_
          push_cast at h1
          linarith
        · rwa [h4]
      have h4 : μ' < min (μ' + c / 8) μ := lt_min (by linarith) h2
      have h5 := min_le_left (μ' + c / 8) μ
      have h6 := min_le_right (μ' + c / 8) μ
      set ν := min (μ' + c / 8) μ
      have h7 : ν < min (ν + c / 8) μ₁ := lt_min (by linarith) (by linarith)
      have h8 := min_le_left (ν + c / 8) μ₁
      exact isBigO_exp_step hie hAe (h _ ⟨by linarith, min_le_right _ _⟩) hs hf hv hB hB₀ hf₀ h3 h7
        hμ' (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge ((μ - μ') / (c / 8))
  rw [div_le_iff₀ (by positivity)] at hn
  exact key n μ' hμ' (by linarith)

/-- **The growth of a solution late.** -/
theorem isBigO_exp_atTop {μ₀ μ₁ μ μ' : ℝ} (hc : 0 < c)
    (h : ∀ m ∈ Icc μ₁ μ₀, IsClear b lam (B₀ - m • ContinuousLinearMap.id ℝ H) c)
    (hs : IsWeak i A B f v) (hf : Continuous f) (hv : Continuous v) (hB : Continuous B)
    (hB₀ : Tendsto B atTop (𝓝 B₀)) (hf₀ : f =O[atTop] fun t => Real.exp (-μ₀ * t))
    (hv₁ : v =O[atTop] fun t => Real.exp (-μ * t)) (hμ : μ₁ < μ) (hμ' : μ' < μ₀) :
    v =O[atTop] fun t => Real.exp (-μ' * t) := by
  have hAe' (k : ι) : (-A) (e k) = (-lam) k • b k := by
    rw [LinearMap.neg_apply, hAe, Pi.neg_apply, neg_smul]
  have hs' : IsWeak i (-A) (fun t => -B (-t)) (fun t => -f (-t)) fun t => v (-t) := fun φ t => by
    refine ((hs φ (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
    simp only [LinearMap.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_right]
    ring
  have hO {g : ℝ → H} {μ : ℝ} (hg : g =O[atTop] fun t => Real.exp (-μ * t)) :
      (fun t => g (-t)) =O[atBot] fun t => Real.exp (- -μ * t) :=
    (hg.comp_tendsto tendsto_neg_atBot_atTop).congr_right fun t => by
      rw [Function.comp_apply, neg_neg, neg_mul, mul_neg, neg_neg]
  have h1 := isBigO_exp_atBot hie hAe' (μ₀ := -μ₀) (μ₁ := -μ₁) (μ := -μ) (μ' := -μ') (B₀ := -B₀) hc
    (fun m hm => ?_) hs' (by fun_prop) (by fun_prop) (by fun_prop)
    (hB₀.comp tendsto_neg_atBot_atTop).neg (hO hf₀).neg_left (hO hv₁) (neg_lt_neg hμ)
    (neg_lt_neg hμ')
  · refine (h1.comp_tendsto tendsto_neg_atTop_atBot).congr (fun t => ?_) fun t => ?_
    · rw [Function.comp_apply, neg_neg]
    · rw [Function.comp_apply, neg_neg, mul_neg, neg_mul]
  · convert (h (-m) ⟨by linarith [hm.2], by linarith [hm.1]⟩).neg using 1
    module

end FurtherProofs.InstantonKnot
