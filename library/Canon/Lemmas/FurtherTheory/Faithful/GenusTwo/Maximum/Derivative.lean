/-
The derivatives of a polynomial at a maximum of its weighted modulus.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondDerivative
import Mathlib.Analysis.Complex.Liouville

/-!
# Derivatives at a maximum

Where the modulus of a polynomial of high degree, with a smooth weight, has a maximum, the weight
determines its first derivatives, and its second ones up to terms of lower order.

## Main results

* `FurtherTheory.Faithful.norm_sum_pderiv_sub_le`: the derivatives of order one and two.
* `FurtherTheory.Faithful.norm_heat_sub_le`: the value of a differential operator of order two.
-/

open Filter Topology
open scoped Matrix

noncomputable section

namespace FurtherTheory.Faithful

/-- A holomorphic function whose modulus is at most `exp (M ‖s‖²)` times the value at zero has no
linear term. -/
theorem deriv_eq_zero_of_norm_le {f : ℂ → ℂ} {M r : ℝ} (hf : DifferentiableAt ℂ f 0) (hr : 0 < r)
    (h : ∀ s, ‖s‖ ≤ r → ‖f s‖ ≤ ‖f 0‖ * Real.exp (M * ‖s‖ ^ 2)) : deriv f 0 = 0 := by
  by_contra h0
  have hf0 : f 0 ≠ 0 := fun hf0 => h0 (by
    have h1 : f =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hr] with s hs
      have := h s (mem_closedBall_zero_iff.1 hs)
      rwa [hf0, norm_zero, zero_mul, norm_le_zero_iff] at this
    rw [h1.deriv_eq, deriv_const])
  set w := f 0 / deriv f 0 with hw
  have h1 : HasDerivAt (fun t : ℝ => f (t * w)) (deriv f 0 * w) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
    have h3 : HasDerivAt f (deriv f 0) (((0 : ℝ) : ℂ) * w) := by simpa using hf.hasDerivAt
    exact h3.comp (0 : ℝ) h2
  have h2 : HasDerivAt (fun t : ℝ => ‖f 0‖ ^ 2 * Real.exp (2 * M * (‖w‖ ^ 2 * t ^ 2))) 0 0 := by
    have h3 := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (‖w‖ ^ 2)).const_mul
      (2 * M)).exp.const_mul (‖f 0‖ ^ 2)
    simpa using h3
  have h3 : IsLocalMin (fun t : ℝ => ‖f 0‖ ^ 2 * Real.exp (2 * M * (‖w‖ ^ 2 * t ^ 2)) -
      ‖f (t * w)‖ ^ 2) 0 := by
    have h4 : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h4.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hr)] with t ht
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (h _ (mem_closedBall_zero_iff.1 ht)) 2
    rw [mul_pow, ← Real.exp_nat_mul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs,
      sq_abs] at h5
    have h6 : ((2 : ℕ) : ℝ) * (M * (t ^ 2 * ‖w‖ ^ 2)) = 2 * M * (‖w‖ ^ 2 * t ^ 2) := by
      push_cast
      ring
    rw [h6] at h5
    simpa using h5
  have h4 := h3.hasDerivAt_eq_zero (h2.sub h1.norm_sq)
  rw [hw, mul_div_cancel₀ _ h0] at h4
  simp at h4
  exact hf0 h4

variable {m : ℕ}

open MvPolynomial in
/-- The derivative of a polynomial along a line, with an exponential factor. -/
theorem hasDerivAt_eval_line (P : MvPolynomial (Fin m) ℂ) (z v : Fin m → ℂ) (c s : ℂ) :
    HasDerivAt (fun s : ℂ => eval (z + s • v) P * Complex.exp (-(c * s)))
      (eval (z + s • v) (∑ a, C (v a) * pderiv a P - C c * P) * Complex.exp (-(c * s))) s := by
  have h1 : HasDerivAt (fun s : ℂ => z + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have h2 : HasDerivAt (fun s : ℂ => Complex.exp (-(c * s))) (Complex.exp (-(c * s)) * -c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).neg.cexp
  refine (((hasFDerivAt_eval P (z + s • v)).comp_hasDerivAt s h1).mul h2).congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, map_sub, map_sum, map_mul, eval_C]
  rw [sub_mul, Finset.sum_congr rfl fun a _ => mul_comm (v a) _]
  ring

open MvPolynomial in
/-- **Derivatives at a maximum.** -/
theorem norm_line_le {P : MvPolynomial (Fin m) ℂ} {z v : Fin m → ℂ} {c : ℂ} {M r : ℝ} (hr : 0 < r)
    (h : ∀ s : ℂ, ‖s‖ ≤ r →
      ‖eval (z + s • v) P‖ ≤ ‖eval z P‖ * Real.exp ((c * s).re + M * ‖s‖ ^ 2)) :
    ∑ a, v a * eval z (pderiv a P) = c * eval z P ∧
      ‖∑ a, ∑ b, v a * v b * eval z (pderiv a (pderiv b P)) - c ^ 2 * eval z P‖ ≤
        2 * Real.exp (M * r ^ 2) / r ^ 2 * ‖eval z P‖ := by
  set f : ℂ → ℂ := fun s => eval (z + s • v) P * Complex.exp (-(c * s)) with hf
  have hf0 : f 0 = eval z P := by simp [hf]
  have hle : ∀ s, ‖s‖ ≤ r → ‖f s‖ ≤ ‖f 0‖ * Real.exp (M * ‖s‖ ^ 2) := fun s hs => by
    have h1 := mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg (Complex.exp (-(c * s))))
    rw [← norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add] at h1
    refine h1.trans_eq ?_
    rw [hf0, Complex.neg_re]
    congr 2
    ring
  have hd := hasDerivAt_eval_line P z v c
  have h1 := deriv_eq_zero_of_norm_le (hd 0).differentiableAt hr hle
  rw [(hd 0).deriv] at h1
  have h2 : ∑ a, v a * eval z (pderiv a P) = c * eval z P := by
    simpa [sub_eq_zero] using h1
  refine ⟨h2, ?_⟩
  have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := f) (c := 0) 2 hr
    (Differentiable.diffContOnCl fun s => (hd s).differentiableAt)
    (C := ‖f 0‖ * Real.exp (M * r ^ 2)) fun s hs => by
      rw [mem_sphere_zero_iff_norm] at hs
      exact (hle s hs.le).trans_eq (by rw [hs])
  have h4 : deriv f = fun s => eval (z + s • v) (∑ a, C (v a) * pderiv a P - C c * P) *
      Complex.exp (-(c * s)) := funext fun s => (hd s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h4, (hasDerivAt_eval_line _ z v c 0).deriv, hf0] at h3
  refine (le_of_eq ?_).trans (h3.trans_eq ?_)
  · have h5 : ∑ a, v a * (c * eval z (pderiv a P)) = c * (c * eval z P) := by
      simp only [mul_left_comm _ c, ← Finset.mul_sum, h2]
    have h6 : ∀ a, v a * ∑ b, v b * eval z (pderiv a (pderiv b P)) =
        ∑ b, v a * v b * eval z (pderiv a (pderiv b P)) := fun a => by
      simp only [Finset.mul_sum, mul_assoc]
    simp only [zero_smul, add_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, map_sub, map_sum,
      pderiv_C_mul, map_mul, eval_C, mul_sub, Finset.sum_sub_distrib, h6, h5, h2]
    congr 1
    ring
  · norm_num
    ring

open MvPolynomial in
/-- **Derivatives at a maximum** of the weighted modulus of a polynomial. -/
theorem norm_sum_pderiv_sub_le {P : MvPolynomial (Fin m) ℂ} {z l : Fin m → ℂ} {M r : ℝ}
    (hr : 0 < r) (h : ∀ v, ‖v‖ ≤ r →
      ‖eval (z + v) P‖ ≤ ‖eval z P‖ * Real.exp ((l ⬝ᵥ v).re + M * ‖v‖ ^ 2))
    (hM : 0 ≤ M) (q : Fin m → Fin m → ℂ) :
    (∀ a, eval z (pderiv a P) = l a * eval z P) ∧
      ‖∑ a, ∑ b, q a b * eval z (pderiv a (pderiv b P)) -
          (∑ a, ∑ b, q a b * l a * l b) * eval z P‖ ≤
        (∑ a, ∑ b, ‖q a b‖) * (12 * Real.exp (M * r ^ 2) / r ^ 2 * ‖eval z P‖) := by
  have h1 := fun (v : Fin m → ℂ) (hv : ‖v‖ ≤ 2) => norm_line_le (P := P) (z := z) (v := v)
    (c := l ⬝ᵥ v) (M := 4 * M) (half_pos hr) fun s hs => by
      have h2 : ‖s • v‖ ≤ 2 * ‖s‖ := by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right hv (norm_nonneg s)
      refine (h (s • v) (h2.trans (by linarith))).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      rw [dotProduct_smul, smul_eq_mul, mul_comm s]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hM
      linarith
  have hs : ∀ a, ‖(Pi.single a 1 : Fin m → ℂ)‖ = 1 := fun a => by rw [Pi.norm_single, norm_one]
  have h2 : ∀ a, eval z (pderiv a P) = l a * eval z P := fun a => by
    have := (h1 (Pi.single a 1) (by rw [hs]; norm_num)).1
    simpa [Pi.single_apply] using this
  refine ⟨h2, ?_⟩
  set H : Fin m → Fin m → ℂ := fun a b => eval z (pderiv a (pderiv b P)) - l a * l b * eval z P
  have hB : ∀ v : Fin m → ℂ, ‖v‖ ≤ 2 → ‖∑ a, ∑ b, v a * v b * H a b‖ ≤
      8 * Real.exp (M * r ^ 2) / r ^ 2 * ‖eval z P‖ := fun v hv => by
    refine (le_of_eq (congrArg _ ?_)).trans ((h1 v hv).2.trans_eq ?_)
    · have h3 : (l ⬝ᵥ v) ^ 2 * eval z P = ∑ a, ∑ b, v a * v b * (l a * l b * eval z P) := by
        rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp only [H, h3, mul_sub, Finset.sum_sub_distrib]
    · rw [div_pow]
      have : 4 * M * (r ^ 2 / 2 ^ 2) = M * r ^ 2 := by ring
      rw [this]
      field_simp
      ring
  have h3 : ∀ a b, ‖H a b‖ ≤ 12 * Real.exp (M * r ^ 2) / r ^ 2 * ‖eval z P‖ := fun a b => by
    have h4 := hB (Pi.single a 1 + Pi.single b 1) ((norm_add_le _ _).trans (by
      rw [hs, hs]
      norm_num))
    have h5 := fun a => hB (Pi.single a 1) (by rw [hs]; norm_num)
    have h6 : H b a = H a b := by
      simp only [H, pderiv_pderiv_swap b a, mul_comm (l b)]
    simp only [Pi.add_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_zero,
      mul_one] at h4 h5
    have h7 : 2 * H a b = (H a a + H b a + (H a b + H b b)) - H a a - H b b := by
      rw [h6]
      ring
    have h8 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add h4 (h5 a))) (h5 b))
    rw [← h7, norm_mul, Complex.norm_two] at h8
    have h9 : 12 * Real.exp (M * r ^ 2) / r ^ 2 * ‖eval z P‖ =
        3 / 2 * (8 * Real.exp (M * r ^ 2) / r ^ 2 * ‖eval z P‖) := by ring
    linarith
  have h4 : ∑ a, ∑ b, q a b * eval z (pderiv a (pderiv b P)) -
      (∑ a, ∑ b, q a b * l a * l b) * eval z P = ∑ a, ∑ b, q a b * H a b := by
    simp only [H, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [h4]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h3 a b) (norm_nonneg _)

open MvPolynomial in
/-- **The heat equation at a maximum** of the weighted modulus of a polynomial, in terms of the
differential `l` of the weight. -/
theorem norm_heat_sub_le {P : MvPolynomial (Fin m) ℂ} {z l : Fin m → ℂ} {M r : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) {k : ℕ} (hk : 0 < k) (hP : eval z P ≠ 0) (h : ∀ v, ‖v‖ ≤ r →
      ‖eval (z + v) P‖ ≤ ‖eval z P‖ * Real.exp (k * ((l ⬝ᵥ v).re + M * ‖v‖ ^ 2)))
    (w : Fin m → ℂ) (q : Fin m → Fin m → ℂ) (n : ℕ) :
    ‖(∑ a, eval z (pderiv a P) * w a -
          (∑ a, ∑ b, q a b * eval z (pderiv a (pderiv b P))) / (2 * k + n)) / eval z P -
        k * (l ⬝ᵥ w - (∑ a, ∑ b, q a b * l a * l b) / 2)‖ ≤
      (∑ a, ∑ b, ‖q a b‖) * (6 * Real.exp (M * r ^ 2) / r ^ 2 + n * ‖l‖ ^ 2) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hsk : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 hk1
  obtain ⟨h1, h2⟩ := norm_sum_pderiv_sub_le (P := P) (z := z) (l := (k : ℂ) • l) (M := k * M)
    (r := r / √k) (by positivity) (fun v hv => by
      refine (h v (hv.trans (div_le_self hr.le hsk))).trans_eq ?_
      have e : ((k : ℂ) • l ⬝ᵥ v).re = k * (l ⬝ᵥ v).re := by
        rw [smul_dotProduct, smul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      rw [e]
      congr 2
      ring) (by positivity) q
  set S := ∑ a, ∑ b, q a b * eval z (pderiv a (pderiv b P))
  set L := ∑ a, ∑ b, q a b * l a * l b with hL
  set A := ∑ a, ∑ b, ‖q a b‖ with hA
  have h3 : ∑ a, ∑ b, q a b * ((k : ℂ) • l) a * ((k : ℂ) • l) b = (k : ℂ) ^ 2 * L := by
    simp only [hL, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h4 : ∑ a, eval z (pderiv a P) * w a = k * (l ⬝ᵥ w) * eval z P := by
    simp only [h1, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h5 : k * M * (r / √k) ^ 2 = M * r ^ 2 := by
    rw [div_pow, Real.sq_sqrt hk'.le]
    field_simp
  have h6 : 12 * Real.exp (M * r ^ 2) / (r / √k) ^ 2 = k * (12 * Real.exp (M * r ^ 2) / r ^ 2) := by
    rw [div_pow, Real.sq_sqrt hk'.le]
    field_simp
  rw [h3, h5, h6] at h2
  have h7 : ‖L‖ ≤ A * ‖l‖ ^ 2 := by
    rw [hL, hA, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul, norm_mul, sq, ← mul_assoc]
    gcongr <;> exact norm_le_pi_norm l _
  have hkn : (2 * k + n : ℂ) ≠ 0 := by
    norm_cast
    omega
  have hn : ‖(2 * k + n : ℂ)‖ = 2 * k + n := by
    rw [← Complex.norm_of_nonneg (r := 2 * (k : ℝ) + n) (by positivity)]
    push_cast
    rfl
  have h8 : (∑ a, eval z (pderiv a P) * w a - S / (2 * k + n)) / eval z P -
      k * (l ⬝ᵥ w - L / 2) =
        k * n / 2 * L / (2 * k + n) - (S - k ^ 2 * L * eval z P) / ((2 * k + n) * eval z P) := by
    have h9 : (n : ℂ) = (2 * k + n) - 2 * k := by ring
    rw [h4]
    set D := (2 * k + n : ℂ)
    rw [h9]
    field_simp
    ring
  rw [h8, mul_add]
  refine (norm_sub_le _ _).trans ((add_comm _ _).trans_le (add_le_add ?_ ?_))
  · rw [norm_div, norm_mul, hn, div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    have h9 : 0 ≤ A * (6 * Real.exp (M * r ^ 2) / r ^ 2) * n * ‖eval z P‖ := by positivity
    linear_combination h9
  · rw [norm_div, hn, norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_two, div_le_iff₀ (by positivity)]
    have h9 : 0 ≤ A * ‖l‖ ^ 2 * n * (3 / 2 * k + n) := by positivity
    linear_combination (k * n / 2 : ℝ) * h7 + h9

end FurtherTheory.Faithful

end
