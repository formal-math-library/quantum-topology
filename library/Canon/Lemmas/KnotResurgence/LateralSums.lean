/-
The Stokes constants of a family of exponential series by lateral Borel sums.
-/
import Canon.Lemmas.ComplementaryLemmas.StirlingStokes
import Canon.Lemmas.FurtherProofs.StokesIntegrality.Ambiguity
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Lateral Borel sums of a family with a lattice of singularities

The Laplace integrals of a function that grows at most exponentially in a sector agree along all
rays of the sector.  So off the imaginary axis, where the singular rays of a finite family do not
accumulate, the Borel sums on either side of a ray have a common value near it, the lateral sum.

## Main results

* `PowerSeries.exists_forall_hasBorelSumAlong`: the common value of the Borel sums in a sector.
* `Resurgence.ExponentialFamily.isStokesData_iff_lateralBorelSum`: the Stokes constants.
-/

open Complex Filter MeasureTheory Set
open scoped Real Topology Interval

noncomputable section

namespace PowerSeries

section Sector

variable {K : ℂ → ℂ} {a b α β : ℝ}

/-- In polar coordinates on a sector a holomorphic function has a primitive. -/
theorem exists_polar_primitive
    (hK : ∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t → DifferentiableAt ℂ K (t * Circle.exp φ)) :
    ∃ P : ℝ → ℝ → ℂ, ∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => P t φ) (Circle.exp φ * K (t * Circle.exp φ)) t ∧
        HasDerivAt (fun φ => P t φ) (t * Circle.exp φ * K (t * Circle.exp φ) * I) φ := by
  have hs : Convex ℝ {w : ℂ | w.im ∈ Ioo a b} := (convex_Ioo a b).linear_preimage imLm
  have ho : IsOpen {w : ℂ | w.im ∈ Ioo a b} := isOpen_Ioo.preimage continuous_im
  have hexp (w : ℂ) : cexp w = (Real.exp w.re : ℝ) * (Circle.exp w.im : ℂ) := by
    rw [Circle.coe_exp, ofReal_exp, ← exp_add, re_add_im]
  obtain ⟨Q, hQ⟩ := hs.exists_forall_hasDerivWithinAt (f := fun w => cexp w * K (cexp w))
    fun w hw => by
      have h := hK _ hw _ (Real.exp_pos w.re)
      rw [← hexp] at h
      exact (differentiableAt_exp.mul (h.comp w differentiableAt_exp)).differentiableWithinAt
  refine ⟨fun t φ => Q (Real.log t + φ * I), fun φ hφ t ht => ?_⟩
  have hw : (Real.log t + φ * I : ℂ) ∈ {w : ℂ | w.im ∈ Ioo a b} := by simpa using hφ
  have hd := (hQ _ hw).hasDerivAt (ho.mem_nhds hw)
  have he : cexp (Real.log t + φ * I) = t * Circle.exp φ := by
    rw [exp_add, ← ofReal_exp, Real.exp_log ht, Circle.coe_exp]
  rw [he] at hd
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => (Real.log t + φ * I : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      (Real.hasDerivAt_log ht.ne').ofReal_comp.add_const _
    refine (hd.comp t h1).congr_deriv ?_
    rw [ofReal_inv]
    field_simp
  · have h1 : HasDerivAt (fun φ : ℝ => (Real.log t + φ * I : ℂ)) (1 * I) φ :=
      ((hasDerivAt_id φ).ofReal_comp.mul_const I).const_add _
    have h2 := hd.comp φ h1
    rwa [one_mul] at h2

/-- The integrals of a holomorphic function along two radii of a sector differ by at most the
length of the arc times the bound on the arc. -/
theorem norm_integral_radius_sub_le
    (hK : ∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t → DifferentiableAt ℂ K (t * Circle.exp φ))
    (h0 : ContinuousAt K 0) (hα : α ∈ Ioo a b) (hβ : β ∈ Ioo a b) {R C : ℝ} (hR : 0 < R)
    (hC : ∀ φ ∈ [[α, β]], ‖K (R * Circle.exp φ)‖ ≤ C) :
    ‖(∫ t in (0 : ℝ)..R, (Circle.exp β : ℂ) * K (t * Circle.exp β)) -
      ∫ t in (0 : ℝ)..R, (Circle.exp α : ℂ) * K (t * Circle.exp α)‖ ≤ R * C * |β - α| := by
  obtain ⟨P, hP⟩ := exists_polar_primitive hK
  have hsub : [[α, β]] ⊆ Ioo a b := fun φ hφ =>
    ⟨(lt_min hα.1 hβ.1).trans_le hφ.1, hφ.2.trans_lt (max_lt hα.2 hβ.2)⟩
  obtain ⟨δ, hδ, hM⟩ := Metric.continuousAt_iff.1 h0 1 one_pos
  set M : ℝ := ‖K 0‖ + 1 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hbound (φ t : ℝ) (ht : 0 ≤ t) (ht' : t < δ) : ‖K (t * Circle.exp φ)‖ ≤ M := by
    have h := hM (x := t * Circle.exp φ) (by simpa [abs_of_nonneg ht] using ht')
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (K (t * Circle.exp φ)) (K 0)]
  have hcont (φ : ℝ) (hφ : φ ∈ Ioo a b) :
      ContinuousOn (fun t : ℝ => (Circle.exp φ : ℂ) * K (t * Circle.exp φ)) (Ici 0) := fun t ht => by
    refine ContinuousAt.continuousWithinAt (continuousAt_const.mul ?_)
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
    · exact ContinuousAt.comp_of_eq h0 (by fun_prop) (by simp)
    · exact ContinuousAt.comp_of_eq (hK φ hφ t ht).continuousAt (by fun_prop) rfl
  -- an arc
  have harc {t D : ℝ} (ht : 0 < t) (hD : ∀ φ ∈ [[α, β]], ‖K (t * Circle.exp φ)‖ ≤ D) :
      ‖P t β - P t α‖ ≤ t * D * |β - α| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := t * D)
      (f := fun φ => P t φ) (f' := fun φ => t * Circle.exp φ * K (t * Circle.exp φ) * I)
      (s := [[α, β]]) (x := α) (y := β) (fun φ hφ => (hP φ (hsub hφ) t ht).2.hasDerivWithinAt)
      (fun φ hφ => ?_) (convex_uIcc α β) left_mem_uIcc right_mem_uIcc
    · simpa [Real.norm_eq_abs] using h
    · rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real, norm_I, mul_one,
        mul_one, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hD φ hφ) ht.le
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hεR, hεδ, hεη⟩ : ∃ ε > 0, ε < R ∧ ε < δ ∧ ε * (M * (|β - α| + 2)) < η := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < R ∧ ε < δ ∧ ε * (M * (|β - α| + 2)) < η :=
      nhdsWithin_le_nhds ((gt_mem_nhds hR).and ((gt_mem_nhds hδ).and
        ((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
          (by simpa using hη))))
    obtain ⟨ε, h, hε⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h⟩
  have hsplit (φ : ℝ) (hφ : φ ∈ Ioo a b) : ∃ E : ℂ, ‖E‖ ≤ ε * M ∧
      (∫ t in (0 : ℝ)..R, (Circle.exp φ : ℂ) * K (t * Circle.exp φ)) = P R φ - P ε φ + E := by
    have hi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : IntervalIntegrable
        (fun t : ℝ => (Circle.exp φ : ℂ) * K (t * Circle.exp φ)) volume x y :=
      ((hcont φ hφ).mono fun t ht => by
        rw [uIcc_of_le hxy] at ht
        exact hx.trans ht.1).intervalIntegrable
    refine ⟨∫ t in (0 : ℝ)..ε, (Circle.exp φ : ℂ) * K (t * Circle.exp φ), ?_, ?_⟩
    · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun t ht => ?_).trans
        (by rw [sub_zero, abs_of_pos hε, mul_comm])
      rw [uIoc_of_le hε.le] at ht
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact hbound φ t ht.1.le (ht.2.trans_lt hεδ)
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hε.le) (hi hε.le hεR.le),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) (hi hε.le hεR.le), add_comm]
      rw [uIcc_of_le hεR.le] at ht
      exact (hP φ hφ t (hε.trans_le ht.1)).1
  obtain ⟨E, hE, h1⟩ := hsplit α hα
  obtain ⟨E', hE', h2⟩ := hsplit β hβ
  have h3 := harc hR hC
  have h4 := harc hε fun φ _ => hbound φ ε hε.le hεδ
  rw [h1, h2, show P R β - P ε β + E' - (P R α - P ε α + E) =
    P R β - P R α - (P ε β - P ε α) + (E' - E) by ring]
  refine (norm_add_le _ _).trans ?_
  have h5 := norm_sub_le (P R β - P R α) (P ε β - P ε α)
  have h6 := norm_sub_le E' E
  nlinarith

/-- The integrals of a holomorphic function that decays exponentially in a sector agree along all
rays of the sector. -/
theorem exists_forall_tendsto_integral_ray (hab : a < b)
    (hK : ∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t → DifferentiableAt ℂ K (t * Circle.exp φ))
    (h0 : ContinuousAt K 0) {c : ℝ} (hc : 0 < c)
    (hC : ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
      ‖K (t * Circle.exp φ)‖ ≤ C * Real.exp (-(c * t))) :
    ∃ s : ℂ, ∀ φ ∈ Ioo a b, Tendsto
      (fun R : ℝ => ∫ t in (0 : ℝ)..R, (Circle.exp φ : ℂ) * K (t * Circle.exp φ)) atTop (𝓝 s) := by
  obtain ⟨φ₀, hφ₀⟩ := nonempty_Ioo.2 hab
  refine ⟨∫ t in Ioi (0 : ℝ), (Circle.exp φ₀ : ℂ) * K (t * Circle.exp φ₀), fun φ hφ => ?_⟩
  obtain ⟨C, hC'⟩ := hC (min φ₀ φ) (max φ₀ φ) (lt_min hφ₀.1 hφ.1) (max_lt hφ₀.2 hφ.2)
  have hlim : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (Circle.exp φ₀ : ℂ) * K (t * Circle.exp φ₀))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), (Circle.exp φ₀ : ℂ) * K (t * Circle.exp φ₀))) := by
    refine intervalIntegral_tendsto_integral_Ioi 0 ?_ tendsto_id
    refine Integrable.mono' (g := fun t => C * Real.exp (-(c * t))) ?_ ?_ ?_
    · simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul C
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ContinuousAt.continuousWithinAt
        (continuousAt_const.mul ?_)) measurableSet_Ioi
      exact ContinuousAt.comp_of_eq (hK φ₀ hφ₀ t ht).continuousAt (by fun_prop) rfl
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact hC' φ₀ ⟨min_le_left _ _, le_max_left _ _⟩ t (le_of_lt ht)
  have hzero : Tendsto (fun R : ℝ =>
      (∫ t in (0 : ℝ)..R, (Circle.exp φ : ℂ) * K (t * Circle.exp φ)) -
        ∫ t in (0 : ℝ)..R, (Circle.exp φ₀ : ℂ) * K (t * Circle.exp φ₀)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => C * |φ - φ₀| * (R * Real.exp (-(c * R)))) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with R hR
      refine (norm_integral_radius_sub_le hK h0 hφ₀ hφ hR fun ψ hψ => hC' ψ hψ R hR.le).trans
        (le_of_eq (by ring))
    · have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)
      have h' := (h.const_mul (c⁻¹)).const_mul (C * |φ - φ₀|)
      rw [mul_zero, mul_zero] at h'
      refine h'.congr fun R => ?_
      simp only [Function.comp_apply, id, pow_one]
      field_simp
  simpa using hzero.add hlim

end Sector

/-- **The Borel sums in a sector have one value** if the Borel transform continues to the sector and
grows at most exponentially there, uniformly away from its sides. -/
theorem exists_forall_hasBorelSumAlong {f : PowerSeries ℂ} {g : ℂ → ℂ} {A a b θ : ℝ} (hab : a < b)
    (hθ : ∀ φ ∈ Ioo a b, |φ - θ| ≤ π / 3) (hg : HasFPowerSeriesAt g (borelSeries f) 0)
    (hA : ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
      AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t)) :
    ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ s, ∀ φ ∈ Ioo a b,
      HasBorelSumAlong f (t * Circle.exp θ) (φ - θ) s := by
  refine ⟨1 / (4 * (|A| + 1)), by positivity, fun u hu => ?_⟩
  have hA4 : A * u ≤ 1 / 4 := by
    have h := hu.2
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [le_abs_self A, hu.1]
  have hz (t φ : ℝ) : (t * Circle.exp (φ - θ) * (u * Circle.exp θ) : ℂ) =
      ((t * u : ℝ) : ℂ) * Circle.exp φ := by
    have h : Circle.exp φ = Circle.exp (φ - θ) * Circle.exp θ := by
      rw [← Circle.exp_add, sub_add_cancel]
    rw [h, Circle.coe_mul]
    push_cast
    ring
  have han (φ : ℝ) (hφ : φ ∈ Ioo a b) (t : ℝ) (ht : 0 ≤ t) :
      AnalyticAt ℂ g (t * Circle.exp (φ - θ) * (u * Circle.exp θ)) := by
    obtain ⟨C, hC⟩ := hA φ φ hφ.1 hφ.2
    rw [hz]
    exact (hC φ ⟨le_rfl, le_rfl⟩ _ (mul_nonneg ht hu.1.le)).1
  obtain ⟨s, hs⟩ := exists_forall_tendsto_integral_ray (a := a - θ) (b := b - θ)
    (K := fun z => cexp (-z) * g (z * (u * Circle.exp θ))) (by linarith)
    (fun φ hφ t ht => by
      have h := han (φ + θ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ t ht.le
      rw [add_sub_cancel_right] at h
      exact (differentiableAt_id.neg.cexp).mul
        (h.differentiableAt.comp (t * Circle.exp φ : ℂ) (differentiableAt_id.mul_const _)))
    ((continuous_exp.comp continuous_neg).continuousAt.mul
      (ContinuousAt.comp_of_eq hg.analyticAt.continuousAt (by fun_prop) (by simp)))
    (c := 1 / 4) (by norm_num) fun a' b' ha' hb' => by
      obtain ⟨C, hC⟩ := hA (a' + θ) (b' + θ) (by linarith) (by linarith)
      refine ⟨C, fun φ hφ t ht => ?_⟩
      have h := (hC (φ + θ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ (t * u)
        (mul_nonneg ht hu.1.le)).2
      have h' := hz t (φ + θ)
      rw [add_sub_cancel_right] at h'
      have hcos : 1 / 2 ≤ Real.cos φ := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs φ]
        have h3 := hθ (φ + θ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        rw [add_sub_cancel_right] at h3
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
      have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)
      have hre : (-((t : ℂ) * Circle.exp φ)).re = -(t * Real.cos φ) := by
        rw [neg_re, re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
      rw [h', norm_mul, norm_exp, hre]
      calc Real.exp (-(t * Real.cos φ)) * ‖g ((t * u : ℝ) * Circle.exp (φ + θ))‖
          ≤ Real.exp (-(t * Real.cos φ)) * (C * Real.exp (A * (t * u))) := by gcongr
        _ = C * Real.exp (-(t * Real.cos φ) + A * (t * u)) := by rw [Real.exp_add]; ring
        _ ≤ C * Real.exp (-(1 / 4 * t)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
          nlinarith
  refine ⟨s, fun φ hφ => ⟨g, hg, fun t ht => han φ hφ t ht, ?_⟩⟩
  simpa only [mul_assoc] using hs (φ - θ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩

end PowerSeries

namespace Resurgence.ExponentialFamily

open PowerSeries
open ComplementaryLemmas.StirlingStokes (hasLateralLimit_of_eventually)
open FurtherProofs.StokesIntegrality (eq_of_hasLateralLimit)

variable {J : Type*} (F : ExponentialFamily J)

/-- Off the imaginary axis the rays through the singular points of a finite family do not
accumulate. -/
theorem eventually_singularPoint_ne [Finite J] {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    ∀ᶠ φ in 𝓝[≠] θ, ∀ σ σ' k, ∀ t : ℝ, 0 < t → F.singularPoint σ σ' k ≠ t * Circle.exp φ := by
  refine eventually_all.2 fun σ => eventually_all.2 fun σ' => ?_
  -- only finitely many points are near the ray
  set c : ℂ := (F.action σ - F.action σ') / (2 * π * I) with hc
  set T : ℝ := |c.re| / (|Real.cos θ| / 2) with hT
  have hfin : {k : ℤ | |c.im + 2 * π * k| ≤ T}.Finite := by
    refine (Set.finite_Icc ⌊(-T - c.im) / (2 * π)⌋ ⌈(T - c.im) / (2 * π)⌉).subset fun k (hk : |_| ≤ T) => ?_
    obtain ⟨h1, h2⟩ := abs_le.1 hk
    refine ⟨Int.cast_le.1 ((Int.floor_le _).trans ?_), Int.cast_le.1 (le_trans ?_ (Int.le_ceil _))⟩
    · rw [div_le_iff₀ Real.two_pi_pos]
      linarith
    · rw [le_div_iff₀ Real.two_pi_pos]
      linarith
  have hre (z : ℂ) (t φ : ℝ) (h : z = t * Circle.exp φ) :
      z.re = t * Real.cos φ ∧ z.im = t * Real.sin φ := by
    rw [h, re_ofReal_mul, im_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  have hpoint (z : ℂ) : ∀ᶠ φ in 𝓝[≠] θ, ∀ t : ℝ, 0 < t → z ≠ t * Circle.exp φ := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact .of_forall fun φ t ht h =>
        mul_ne_zero (ofReal_ne_zero.2 ht.ne') (Circle.coe_ne_zero _) h.symm
    have hd : HasDerivAt (fun φ => z.im * Real.cos φ - z.re * Real.sin φ)
        (z.im * -Real.sin θ - z.re * Real.cos θ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul _).sub ((Real.hasDerivAt_sin θ).const_mul _)
    have hne : ∀ᶠ φ in 𝓝[≠] θ, z.im * Real.cos φ - z.re * Real.sin φ ≠ 0 := by
      by_cases h0 : z.im * -Real.sin θ - z.re * Real.cos θ = 0
      · refine nhdsWithin_le_nhds (hd.continuousAt.eventually_ne fun h => hz ?_)
        have h1 := Real.sin_sq_add_cos_sq θ
        refine Complex.ext ?_ ?_ <;> simp only [zero_re, zero_im]
        · linear_combination -z.re * h1 - Real.sin θ * h - Real.cos θ * h0
        · linear_combination -z.im * h1 + Real.cos θ * h - Real.sin θ * h0
      · exact hd.eventually_ne h0
    filter_upwards [hne] with φ hφ t _ h
    obtain ⟨h1, h2⟩ := hre z t φ h
    rw [h1, h2] at hφ
    exact hφ (by ring)
  have hcos : ∀ᶠ φ in 𝓝[≠] θ, |Real.cos θ| / 2 < |Real.cos φ| :=
    nhdsWithin_le_nhds (continuousAt_const.eventually_lt (Real.continuous_cos.abs.continuousAt)
      (half_lt_self (abs_pos.2 hθ)))
  filter_upwards [hcos, hfin.eventually_all.2 fun k _ => hpoint (F.singularPoint σ σ' k)]
    with φ h1 h2 k t ht h
  refine h2 k ?_ t ht h
  obtain ⟨h3, h4⟩ := hre _ t φ h
  have h5 : F.singularPoint σ σ' k = c + (2 * π * k : ℝ) * I := by
    rw [singularPoint, hc]
    push_cast
    ring
  rw [h5] at h3 h4
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one,
    add_zero] at h3 h4
  have h6 : t * |Real.cos φ| = |c.re| := by rw [h3, abs_mul, abs_of_pos ht]
  have h7 : t ≤ T := by
    rw [hT, le_div_iff₀ (half_pos (abs_pos.2 hθ)), ← h6]
    exact mul_le_mul_of_nonneg_left h1.le ht.le
  show |c.im + 2 * π * k| ≤ T
  rw [h4, abs_mul, abs_of_pos ht]
  exact (mul_le_of_le_one_right ht.le (Real.abs_sin_le_one φ)).trans h7

variable {F}

/-- Off the imaginary axis the lateral sums of a finite family exist near the origin. -/
theorem exists_lateralBorelSum [Finite J]
    (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
        ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
      ∃ (g : ℂ → ℂ) (A : ℝ), HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
        ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
          AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
    {θ : ℝ} (hθ : Real.cos θ ≠ 0) (σ : J) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∃ s, HasUpperLateralBorelSum (F.series σ) (t * Circle.exp θ) s) ∧
      ∃ s, HasLowerLateralBorelSum (F.series σ) (t * Circle.exp θ) s := by
  obtain ⟨δ, hδ, hδ', h⟩ : ∃ δ > 0, δ ≤ π / 3 ∧ ∀ φ, φ ≠ θ → |φ - θ| < δ →
      ∀ σ σ' k, ∀ t : ℝ, 0 < t → F.singularPoint σ σ' k ≠ t * Circle.exp φ := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 (F.eventually_singularPoint_ne hθ)
    exact ⟨min δ (π / 3), lt_min hδ (by positivity), min_le_right _ _, fun φ hφ h' =>
      h ⟨h'.trans_le (min_le_left _ _), hφ⟩⟩
  refine .and ?_ ?_
  · obtain ⟨g, A, hg, hA⟩ := hF σ θ (θ + δ) (by linarith) fun φ hφ t ht σ' k =>
      h φ hφ.1.ne' (abs_lt.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) σ σ' k t ht
    obtain ⟨r, hr, hs⟩ := exists_forall_hasBorelSumAlong (θ := θ) (by linarith)
      (fun φ hφ => abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) hg hA
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    obtain ⟨s, hs⟩ := hs t ht
    refine ⟨s, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    simpa using hs (θ + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · obtain ⟨g, A, hg, hA⟩ := hF σ (θ - δ) θ (by linarith) fun φ hφ t ht σ' k =>
      h φ hφ.2.ne (abs_lt.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) σ σ' k t ht
    obtain ⟨r, hr, hs⟩ := exists_forall_hasBorelSumAlong (θ := θ) (by linarith)
      (fun φ hφ => abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) hg hA
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    obtain ⟨s, hs⟩ := hs t ht
    refine ⟨s, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ)] with x hx
    simpa using hs (θ + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **The Stokes constants by lateral Borel sums.**  Let a finite family be given whose Borel
transforms continue to all sectors without singular points and grow at most exponentially there.
Then `S` are its Stokes constants if and only if on each ray, for small `τ`, the lateral Borel sums
`s₊` and `s₋` of the series `Φ_σ = exp (V_σ / (2πiτ)) φ_σ` satisfy
`s₊(Φ_σ) - s₋(Φ_σ) = ∑ S_σσ'^(k) q̃^k s₋(Φ_σ')` with `q̃ = exp (-2πi/τ)`.  On the imaginary axis,
where the singular rays accumulate, the lateral sums are limits. -/
theorem isStokesData_iff_lateralBorelSum [Finite J]
    (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
        ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
      ∃ (g : ℂ → ℂ) (A : ℝ), HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
        ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
          AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
    (S : J → J → ℤ → ℂ) :
    F.IsStokesData S ↔
      (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
      (∀ σ σ' k, F.singularPoint σ σ' k = 0 → S σ σ' k = 0) ∧
      ∀ θ : ℝ, ∃ r > (0 : ℝ), ∀ τ : ℂ, (∃ t ∈ Ioo 0 r, (t : ℂ) * Circle.exp θ = τ) →
        ∃ upper lower : J → ℂ,
          (Real.cos θ ≠ 0 → ∀ σ, HasUpperLateralBorelSum (F.series σ) τ (upper σ) ∧
            HasLowerLateralBorelSum (F.series σ) τ (lower σ)) ∧
          (Real.cos θ = 0 → ∀ σ, (F.series σ).HasLateralLimit τ (𝓝[>] 0) (upper σ) ∧
            (F.series σ).HasLateralLimit τ (𝓝[<] 0) (lower σ)) ∧
          ∀ σ, HasSum (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 * (exp (-2 * π * I / τ) ^ p.1.2 *
              (exp (F.action p.1.1 / (2 * π * I * τ)) * lower p.1.1)))
            (exp (F.action σ / (2 * π * I * τ)) * upper σ -
              exp (F.action σ / (2 * π * I * τ)) * lower σ) := by
  have hterm (σ σ' : J) (k : ℤ) (τ : ℂ) (hτ : τ ≠ 0) :
      exp (F.action σ / (2 * π * I * τ)) * exp (-F.singularPoint σ σ' k / τ) =
        exp (-2 * π * I / τ) ^ k * exp (F.action σ' / (2 * π * I * τ)) := by
    rw [← exp_int_mul, ← exp_add, ← exp_add, singularPoint]
    congr 1
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring
  have hsum (σ : J) (θ : ℝ) (τ : ℂ) (hτ : τ ≠ 0) (upper lower : J → ℂ) :
      HasSum (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
          exp (-F.singularPoint σ p.1.1 p.1.2 / τ) * lower p.1.1) (upper σ - lower σ) ↔
        HasSum (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 * (exp (-2 * π * I / τ) ^ p.1.2 *
            (exp (F.action p.1.1 / (2 * π * I * τ)) * lower p.1.1)))
          (exp (F.action σ / (2 * π * I * τ)) * upper σ -
            exp (F.action σ / (2 * π * I * τ)) * lower σ) := by
    rw [← mul_sub, ← hasSum_mul_left_iff (exp_ne_zero (F.action σ / (2 * π * I * τ)))]
    refine iff_of_eq (congrArg (HasSum · _) (funext fun p => ?_))
    linear_combination (S σ p.1.1 p.1.2 * lower p.1.1) * hterm σ p.1.1 p.1.2 τ hτ
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun θ => ?_
  have hτ0 {r t : ℝ} (ht : t ∈ Ioo 0 r) : (t : ℂ) * Circle.exp θ ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 ht.1.ne') (Circle.coe_ne_zero _)
  constructor
  · rintro ⟨r, hr, h⟩
    by_cases hθ : Real.cos θ = 0
    · refine ⟨r, hr, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨upper, lower, h1, h2⟩ := h t ht
      exact ⟨upper, lower, fun h => absurd hθ h, fun _ => h1, fun σ =>
        (hsum σ θ _ (hτ0 ht) upper lower).1 (h2 σ)⟩
    · obtain ⟨r', hr', h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (eventually_all.2 fun σ => exists_lateralBorelSum hF hθ σ)
      refine ⟨min r r', lt_min hr hr', ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨upper, lower, h1, h2⟩ := h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      refine ⟨upper, lower, fun _ σ => ?_, fun h => absurd h hθ, fun σ =>
        (hsum σ θ _ (hτ0 ht) upper lower).1 (h2 σ)⟩
      obtain ⟨⟨s, hs⟩, s', hs'⟩ := h' ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ σ
      rw [eq_of_hasLateralLimit (h1 σ).1 (hasLateralLimit_of_eventually hs),
        eq_of_hasLateralLimit (h1 σ).2 (hasLateralLimit_of_eventually hs')]
      exact ⟨hs, hs'⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨upper, lower, h1, h2, h3⟩ := h _ ⟨t, ht, rfl⟩
    refine ⟨upper, lower, fun σ => ?_, fun σ => (hsum σ θ _ (hτ0 ht) upper lower).2 (h3 σ)⟩
    by_cases hθ : Real.cos θ = 0
    · exact h2 hθ σ
    · exact ⟨hasLateralLimit_of_eventually (h1 hθ σ).1, hasLateralLimit_of_eventually (h1 hθ σ).2⟩

end Resurgence.ExponentialFamily

end
