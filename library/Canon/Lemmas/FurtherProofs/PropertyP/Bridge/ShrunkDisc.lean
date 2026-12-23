/-
A disc less points is mapped into a smaller disc less discs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneMap

/-!
# Discs with larger holes

The unit disc less some points of the diameter is diffeomorphic to a part of itself which keeps a
distance from the circle and from the points.

## Main result

* `FurtherProofs.PropertyP.exists_shrink`: the map of the disc less the points.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {m : ℕ} {c : Fin m → ℝ} {μ R : ℝ}

theorem planeDeriv_smul (a : ℝ) {γ : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℝ γ w) :
    planeDeriv (fun w => a • γ w) w = a • planeDeriv γ w := by
  rw [planeDeriv, fderiv_fun_const_smul h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeDeriv]

theorem planeDeriv_translate (a : ℂ) (γ : ℂ → ℂ) (w : ℂ) :
    planeDeriv (fun w => a + γ (w - a)) w = planeDeriv γ (w - a) := by
  rw [planeDeriv, fderiv_const_add, fderiv_comp_sub]
  rfl

/-- **Holes in the plane are made larger**, if they are far from each other. -/
private theorem exists_pushes (hμ : 0 < μ) (hR : 4 * μ ≤ R)
    (hc : ∀ i j, i ≠ j → 4 * R < |c i - c j|) : ∃ P : ℂ → ℂ,
    (∀ z : ℂ, (∀ i, z ≠ c i) → ContDiffAt ℝ ∞ P z ∧ 0 < (planeDeriv P z).det ∧
      0 ≤ (planeDeriv P z).trace ∧ (0 < z.im → 0 < (P z).im) ∧
      (P z = z ∨ ∃ i, ‖P z - c i‖ ≤ R) ∧
      ∀ i, μ * ‖z - c i‖ ≤ ((P z - c i) * conj (z - c i)).re) ∧
    InjOn P {z | ∀ i, z ≠ c i} := by
  obtain ⟨p, hp, hpi, hpR, hpR'⟩ := exists_push hμ hR
  have hc' : ∀ i j, i ≠ j → 4 * R < ‖(c i : ℂ) - c j‖ := fun i j hij => by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hc i j hij
  have hfar : ∀ {i j : Fin m} {z : ℂ}, i ≠ j → ‖z - c i‖ ≤ R → 3 * R < ‖z - c j‖ :=
    fun {i j z} hij hz => by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (c i : ℂ) z (c j)
      rw [norm_sub_rev (c i : ℂ) z] at h1
      linarith [hc' i j hij]
  have hpn : ∀ w ≠ 0, ‖w‖ ≤ R → ‖p w‖ ≤ R := fun w _ h => h.lt_or_eq.elim
    (fun h => (hpR' w h).le) fun h => by rw [hpR w h.ge, h]
  have hop : ∀ i, IsOpen {z : ℂ | R < ‖z - c i‖} := fun i =>
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  set P : ℂ → ℂ := fun z => z + ∑ i, (p (z - c i) - (z - c i)) with hP
  -- near a point at most one hole matters
  have h1 : ∀ {i} {z : ℂ}, ‖z - c i‖ ≤ R → P =ᶠ[𝓝 z] fun z => c i + p (z - c i) :=
      fun {i z} hz => by
    have h2 : ∀ j, ∀ᶠ y : ℂ in 𝓝 z, i ≠ j → R < ‖y - c j‖ := fun j => by
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · filter_upwards [(hop j).mem_nhds (show R < ‖z - c j‖ by linarith [hfar hij hz])]
          with y hy _ using hy
    filter_upwards [Filter.eventually_all.2 h2] with y hy
    rw [hP]
    simp only
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hpR _ (hy j hj.symm).le, sub_self])
      fun h => absurd (Finset.mem_univ i) h]
    ring
  have h2 : ∀ {z : ℂ}, (∀ i, R ≤ ‖z - c i‖) → P z = z := fun {z} hz => by
    rw [hP]
    simp only
    rw [Finset.sum_eq_zero fun i _ => by rw [hpR _ (hz i), sub_self], add_zero]
  have h3 : ∀ {z : ℂ}, (∀ i, R < ‖z - c i‖) → P =ᶠ[𝓝 z] id := fun {z} hz => by
    filter_upwards [Filter.eventually_all.2 fun i => (hop i).mem_nhds (hz i)] with y hy
    exact h2 fun i => le_of_lt (hy i)
  -- the holes are kept
  have h4 : ∀ {i} {z : ℂ}, (∀ j, z ≠ c j) → (‖P z - c i‖ < R ↔ ‖z - c i‖ < R) := fun {i z} hz => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra! h5
      by_cases h6 : ∀ j, R ≤ ‖z - c j‖
      · rw [h2 h6] at h
        exact h.not_ge h5
      · push Not at h6
        obtain ⟨j, hj⟩ := h6
        have hij : j ≠ i := fun h => by
          rw [h] at hj
          exact hj.not_ge h5
        have h7 : ‖P z - c j‖ ≤ R := by
          rw [(h1 hj.le).eq_of_nhds, add_sub_cancel_left]
          exact (hpR' _ hj).le
        linarith [hfar hij h7]
    · rw [(h1 h.le).eq_of_nhds, add_sub_cancel_left]
      exact hpR' _ h
  refine ⟨P, fun z hz => ?_, fun z hz w hw h => ?_⟩
  · by_cases h5 : ∀ i, R < ‖z - c i‖
    · have h6 := h3 h5
      have h7 : planeDeriv P z = 1 := by
        rw [planeDeriv, h6.fderiv_eq, fderiv_id]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [h7, h6.eq_of_nhds]
      refine ⟨contDiffAt_id.congr_of_eventuallyEq h6, by simp, by simp, id, .inl rfl, fun i => ?_⟩
      rw [id, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, sq]
      exact mul_le_mul_of_nonneg_right (by linarith [h5 i]) (norm_nonneg _)
    · push Not at h5
      obtain ⟨i, hi⟩ := h5
      have h6 := h1 hi
      obtain ⟨h7, h8, ⟨t, ht, hpt⟩, h9, h10⟩ := hp (z - c i) (sub_ne_zero.2 (hz i))
      have h11 := hpn _ (sub_ne_zero.2 (hz i)) hi
      have h12 : planeDeriv P z = planeDeriv p (z - c i) := by
        rw [planeDeriv, h6.fderiv_eq]
        exact planeDeriv_translate (c i) p z
      rw [h12, h6.eq_of_nhds]
      refine ⟨(contDiffAt_const.add (h7.comp z (contDiffAt_id.sub
        contDiffAt_const))).congr_of_eventuallyEq h6, h9, h10, fun h => ?_,
        .inr ⟨i, by rwa [add_sub_cancel_left]⟩, fun k => ?_⟩
      · rw [hpt]
        simpa using mul_pos ht h
      · by_cases hik : i = k
        · subst hik
          rw [add_sub_cancel_left, hpt, Complex.real_smul, mul_assoc, Complex.mul_conj',
            ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re, sq, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [hpt, norm_smul, Real.norm_of_nonneg ht.le] at h8
          exact h8.le
        · have h13 := hfar hik hi
          have h14 : ‖p (z - c i) - (z - c i)‖ ≤ R := by
            have h15 : p (z - c i) - (z - c i) = (t - 1) • (z - c i) := by
              rw [hpt, sub_smul, one_smul]
            rw [hpt, norm_smul, Real.norm_of_nonneg ht.le] at h11
            rw [h15, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg (z - c i)),
              ← abs_mul, abs_le]
            have := mul_nonneg ht.le (norm_nonneg (z - c i))
            constructor <;> nlinarith [norm_nonneg (z - c i)]
          have h15 : (c i + p (z - c i) - c k) * conj (z - c k) = (z - c k) * conj (z - c k) +
              (p (z - c i) - (z - c i)) * conj (z - c k) := by ring
          have h16 := (neg_le_abs _).trans (Complex.abs_re_le_norm
            ((p (z - c i) - (z - c i)) * conj (z - c k)))
          rw [norm_mul, Complex.norm_conj] at h16
          have h17 := mul_le_mul_of_nonneg_right h14 (norm_nonneg (z - c k))
          rw [h15, Complex.mul_conj', ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re]
          nlinarith [norm_nonneg (z - c k)]
  · by_cases h5 : ∃ i, ‖z - c i‖ < R
    · obtain ⟨i, hi⟩ := h5
      have hi' : ‖w - c i‖ < R := (h4 hw).1 (h ▸ (h4 hz).2 hi)
      rw [(h1 hi.le).eq_of_nhds, (h1 hi'.le).eq_of_nhds, add_right_inj] at h
      exact sub_left_injective (hpi (sub_ne_zero.2 (hz i)) (sub_ne_zero.2 (hw i)) h)
    · have h6 : ∀ i, R ≤ ‖w - c i‖ := fun i => by
        by_contra! h6
        exact h5 ⟨i, (h4 hz).1 (h ▸ (h4 hw).2 h6)⟩
      push Not at h5
      rwa [h2 h5, h2 h6] at h

/-- **Discs with larger holes**: the unit disc less the points `c` is mapped into a smaller disc
less discs around these points. -/
theorem exists_shrink (hc : Injective c) (hc1 : ∀ i, |c i| < 1) :
    ∃ (γ a : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ (∀ i, |c i| + 4 * ε < 1) ∧
      (∀ i j, i ≠ j → 4 * ε < |c i - c j|) ∧ InjOn γ {z | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} ∧
      ContinuousOn a {z | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} ∧ ∀ z : ℂ, ‖z‖ < 1 → (∀ i, z ≠ c i) →
        ContDiffAt ℝ ∞ γ z ∧ 0 < (planeDeriv γ z).det ∧ 0 ≤ (planeDeriv γ z).trace ∧
        a z ^ 2 * ∏ i, (z - c i) = ∏ i, (γ z - c i) ∧ ‖γ z‖ < 1 - ε ∧ (∀ i, ε < ‖γ z - c i‖) ∧
        (0 < z.im → 0 < (γ z).im) := by
  obtain ⟨ε, ⟨h1, h2, h3⟩, hε⟩ : ∃ ε : ℝ, (ε < 1 / 3 ∧ (∀ i, |c i| + 12 * ε < 1) ∧
      ∀ i j, i ≠ j → 4 * (12 * ε) < |c i - c j|) ∧ ε ∈ Ioi 0 := by
    have h0 : ∀ {a b : ℝ} (r : ℝ), a < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + r * ε < b :=
      fun {a b} r h => by
        have h1 : Filter.Tendsto (fun ε => a + r * ε) (𝓝 0) (𝓝 (a + r * 0)) :=
          Continuous.tendsto (by fun_prop) 0
        rw [mul_zero, add_zero] at h1
        exact (h1.eventually_lt_const h).filter_mono nhdsWithin_le_nhds
    refine (Filter.Eventually.and (.and ?_ (.and (Filter.eventually_all.2 fun i => h0 12 (hc1 i))
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_)))
        self_mem_nhdsWithin).exists
    · simpa using h0 1 (show (0 : ℝ) < 1 / 3 by norm_num)
    · by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · filter_upwards [h0 48 (abs_pos.2 (sub_ne_zero.2 (hc.ne hij)))] with ε h _
        linarith
  have hε : 0 < ε := hε
  obtain ⟨P, hP, hPi⟩ := exists_pushes (μ := 3 * ε) (R := 12 * ε) (by linarith) (by linarith) h3
  have hε1 : 0 < 1 - ε := by linarith
  set γ : ℂ → ℂ := fun z => (1 - ε) • P z with hγ
  have key : ∀ z : ℂ, (∀ i, z ≠ c i) → ∀ i, ε * ‖z - c i‖ < ((γ z - c i) * conj (z - c i)).re :=
    fun z hz i => by
      have h4 := (hP z hz).2.2.2.2.2 i
      have h5 : (γ z - c i) * conj (z - c i) = (1 - ε : ℝ) * ((P z - c i) * conj (z - c i)) -
          (ε * c i : ℝ) * conj (z - c i) := by
        simp only [hγ, Complex.real_smul]
        push_cast
        ring
      have h6 : 0 < ‖z - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz i))
      have h7 : ε * c i * (conj (z - c i)).re ≤ ε * ‖z - c i‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hε, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        have h8 := Complex.abs_re_le_norm (conj (z - c i))
        rw [Complex.norm_conj] at h8
        nlinarith [abs_nonneg (c i), hc1 i, abs_nonneg (conj (z - c i)).re]
      rw [h5, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have h8 := mul_le_mul_of_nonneg_left h4 hε1.le
      nlinarith [mul_pos hε h6]
  have hslit : ∀ z : ℂ, (∀ i, z ≠ c i) → ∀ i, (γ z - c i) / (z - c i) ∈ Complex.slitPlane :=
    fun z hz i => by
      refine .inl ?_
      have h4 := key z hz i
      have h5 : 0 < ‖z - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz i))
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal,
        Complex.normSq_eq_norm_sq]
      have := (mul_pos hε h5).trans h4
      positivity
  refine ⟨γ, fun z => ∏ i, ((γ z - c i) / (z - c i)) ^ ((2 : ℕ) : ℂ)⁻¹, ε, hε,
    fun i => by linarith [h2 i], fun i j hij => by linarith [h3 i j hij],
    fun z hz w hw h => hPi hz.2 hw.2 (smul_right_injective ℂ hε1.ne' h), ?_, fun z hz1 hz => ?_⟩
  · refine continuousOn_finsetProd _ fun i _ => ContinuousOn.cpow_const (fun z hz => ?_)
      fun z hz => hslit z hz.2 i
    have h4 : ContinuousAt γ z := (hP z hz.2).1.continuousAt.const_smul (1 - ε)
    exact ((h4.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.2 (hz.2 i))).continuousWithinAt
  · obtain ⟨h4, h5, h6, h7, h8, -⟩ := hP z hz
    have h9 : planeDeriv γ z = (1 - ε) • planeDeriv P z :=
      planeDeriv_smul _ (h4.differentiableAt (by simp))
    refine ⟨h4.const_smul (1 - ε), ?_, ?_, ?_, ?_, fun i => ?_, fun h => ?_⟩
    · rw [h9, Matrix.det_smul]
      positivity
    · rw [h9, Matrix.trace_smul]
      exact mul_nonneg hε1.le h6
    · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.cpow_nat_inv_pow _ two_ne_zero, div_mul_cancel₀ _ (sub_ne_zero.2 (hz i))]
    · have h10 : ‖P z‖ < 1 := by
        rcases h8 with h8 | ⟨i, hi⟩
        · rwa [h8]
        · have h11 := norm_le_norm_sub_add (P z) (c i)
          rw [Complex.norm_real, Real.norm_eq_abs] at h11
          linarith [h2 i]
      rw [hγ]
      simp only
      rw [norm_smul, Real.norm_of_nonneg hε1.le]
      exact mul_lt_of_lt_one_right hε1 h10
    · have h10 := key z hz i
      have h11 := h10.trans_le (Complex.re_le_norm _)
      rw [norm_mul, Complex.norm_conj] at h11
      exact lt_of_mul_lt_mul_right h11 (norm_nonneg _)
    · simpa [hγ] using mul_pos hε1 (h7 h)

end FurtherProofs.PropertyP
