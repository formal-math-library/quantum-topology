/-
The automorphisms across the half-planes are unique.
-/
import Canon.Gauge.AsymptoticExpansion.Proofs.ConjectureProofs.PhaseUniqueness
import Canon.Lemmas.KnotResurgence.HalfPlaneJump.Connection
import Canon.Lemmas.KnotResurgence.SectorExpansion
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The Stokes matrices are determined by the family

The Borel sums of a family on the two sides of a half-plane are connected by series in
`q̃ = exp (-2 π i / τ)`.  At the points `1 / (z + n)`, where `q̃` is constant, the sums are
asymptotic to their series, so the coefficients can be told apart: the connection formula holds for
one matrix only.  If the family has Stokes constants, this is the Stokes matrix composed of them.

Members whose exponentials agree up to a power of `q̃` are supposed to have linearly independent
series.  Without this the constants are not unique
(`FurtherProofs.StokesIntegrality.isStokesData_trade`).

## Main results

* `Resurgence.ExponentialFamily.HasUpperHalfPlaneJump.unique`,
  `Resurgence.ExponentialFamily.HasLowerHalfPlaneJump.unique`: the matrices are unique.
* `Resurgence.ExponentialFamily.IsStokesData.hasHalfPlaneJump_iff`: they are the Stokes matrices.
-/

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace Resurgence

/-- A finite sum of geometric sequences with different ratios, whose coefficients have leading terms
in the powers of a slowly decreasing sequence, does not vanish. -/
theorem eq_empty_of_sum_pow_mul_eq_zero {Λ : Finset ℂ} (h0 : ∀ z ∈ Λ, z ≠ 0) {h : ℂ → ℕ → ℂ}
    {m : ℂ → ℕ} {A : ℂ → ℂ} {t : ℕ → ℂ} (ht0 : ∀ᶠ n in atTop, t n ≠ 0)
    (ht : Tendsto t atTop (𝓝 0)) {C : ℝ} (htC : ∀ᶠ n : ℕ in atTop, ‖(t n)⁻¹‖ ≤ C * n)
    (hh : ∀ z ∈ Λ, Tendsto (fun n => h z n / t n ^ m z) atTop (𝓝 (A z))) (hA : ∀ z ∈ Λ, A z ≠ 0)
    (hs : ∀ᶠ n in atTop, ∑ z ∈ Λ, z ^ n * h z n = 0) : Λ = ∅ := by
  classical
  by_contra hne
  obtain ⟨z₁, hz₁, hmax⟩ := Λ.exists_max_image norm (Finset.nonempty_iff_ne_empty.2 hne)
  set ρ : ℝ := ‖z₁‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (h0 z₁ hz₁)
  obtain ⟨z₀, hz₀, hmin⟩ := (Λ.filter fun z => ‖z‖ = ρ).exists_min_image m
    ⟨z₁, Finset.mem_filter.2 ⟨hz₁, rfl⟩⟩
  obtain ⟨hz₀, hzρ⟩ := Finset.mem_filter.1 hz₀
  -- the terms that dominate
  let B (z : ℂ) : ℂ := if ‖z‖ = ρ ∧ m z = m z₀ then A z else 0
  have hB : ∀ z ∈ Λ, Tendsto (fun n => (z / ρ) ^ n * (h z n / t n ^ m z₀) - B z * (z / ρ) ^ n) atTop
      (𝓝 0) := by
    intro z hz
    have h1 : ‖z / ρ‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ0.le]
    rcases (hmax z hz).eq_or_lt with h2 | h2
    · have h3 : Tendsto (fun n => h z n / t n ^ m z₀) atTop (𝓝 (B z)) := by
        rcases (hmin z (Finset.mem_filter.2 ⟨hz, h2⟩)).eq_or_lt with h4 | h4
        · simp only [B]
          rw [if_pos ⟨h2, h4.symm⟩, h4]
          exact hh z hz
        · simp only [B]
          rw [if_neg fun h => h4.ne h.2.symm]
          have h5 := (hh z hz).mul (ht.pow (m z - m z₀))
          rw [zero_pow (Nat.sub_ne_zero_of_lt h4), mul_zero] at h5
          refine h5.congr' (ht0.mono fun n hn => ?_)
          have h6 : t n ^ m z = t n ^ (m z - m z₀) * t n ^ m z₀ := by
            rw [← pow_add, Nat.sub_add_cancel h4.le]
          rw [h6]
          field_simp
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_iff_norm_sub_tendsto_zero.1 h3).congr fun n => ?_
      rw [mul_comm (B z), ← mul_sub, norm_mul, norm_pow, h1, h2, div_self hρ0.ne', one_pow, one_mul]
    · have h3 : B z = 0 := if_neg fun h => h2.ne h.1
      simp only [h3, zero_mul, sub_zero]
      have h4 : Tendsto (fun n : ℕ => |C| ^ m z₀ * ((n : ℝ) ^ m z₀ * (‖z‖ / ρ) ^ n) *
          (‖A z‖ + 1)) atTop (𝓝 0) := by
        have h5 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (m z₀) (r := ‖z‖ / ρ) (by
          rw [abs_of_nonneg (by positivity)]
          exact (div_lt_one hρ0).2 h2)).const_mul (|C| ^ m z₀)
        simpa using h5.mul_const (‖A z‖ + 1)
      refine squeeze_zero_norm' ?_ h4
      have h5 := (hh z hz).norm.eventually (gt_mem_nhds (lt_add_one ‖A z‖))
      have h6 := ht.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
      filter_upwards [h5, h6, ht0, htC] with n h5 h6 h7 h8
      have h9 : h z n / t n ^ m z₀ = (t n)⁻¹ ^ m z₀ * (t n ^ m z * (h z n / t n ^ m z)) := by
        rw [inv_pow]
        field_simp
      rw [h9, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, h1]
      have h10 : ‖(t n)⁻¹‖ ^ m z₀ ≤ |C| ^ m z₀ * (n : ℝ) ^ m z₀ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h8.trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) n.cast_nonneg)) _
      have h11 : ‖t n‖ ^ m z * ‖h z n / t n ^ m z‖ ≤ ‖A z‖ + 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h6.le)).trans h5.le
      calc (‖z‖ / ρ) ^ n * (‖(t n)⁻¹‖ ^ m z₀ * (‖t n‖ ^ m z * ‖h z n / t n ^ m z‖))
          ≤ (‖z‖ / ρ) ^ n * (|C| ^ m z₀ * (n : ℝ) ^ m z₀ * (‖A z‖ + 1)) := by gcongr
        _ = _ := by ring
  have hsum : Tendsto (fun n : ℕ => ∑ z ∈ Λ, B z * (z / ρ) ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum Λ hB
    rw [Finset.sum_const_zero] at h1
    have h2 := h1.neg
    rw [neg_zero] at h2
    refine h2.congr' ((hs.and ht0).mono fun n hn => ?_)
    have h3 : ∑ z ∈ Λ, (z / ρ) ^ n * (h z n / t n ^ m z₀) = 0 := by
      have h4 : ∑ z ∈ Λ, (z / ρ) ^ n * (h z n / t n ^ m z₀) =
          ((ρ : ℂ) ^ n * t n ^ m z₀)⁻¹ * ∑ z ∈ Λ, z ^ n * h z n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [div_pow]
        ring
      rw [h4, hn.1, mul_zero]
    rw [Finset.sum_sub_distrib, h3, zero_sub, neg_neg]
  have hinj : InjOn (fun z : ℂ => z / ρ) (Λ.filter fun z => ‖z‖ = ρ) := fun z _ w _ h => by
    simpa [hρ0.ne'] using h
  have h1 := ConjectureProofs.AsymptoticExpansion.coeff_eq_zero_of_tendsto_zero
    ((Λ.filter fun z => ‖z‖ = ρ).image fun z => z / ρ) (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, (Finset.mem_filter.1 hz).2,
        div_self hρ0.ne']) (fun w => B (w * ρ)) (hsum.congr fun n => by
      rw [Finset.sum_image hinj, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h2 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
      split_ifs with h
      · rw [div_mul_cancel₀ _ h2]
      · simp only [B]
        rw [if_neg fun h' => h h'.1, zero_mul])
    (z₀ / ρ) (Finset.mem_image.2 ⟨z₀, Finset.mem_filter.2 ⟨hz₀, hzρ⟩, rfl⟩)
  have h2 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  simp only [B, div_mul_cancel₀ _ h2, hzρ, and_self, if_true] at h1
  exact hA z₀ hz₀ h1

/-- An absolutely convergent Fourier series that vanishes has vanishing coefficients. -/
theorem eq_zero_of_forall_hasSum_fourier {d : ℤ → ℂ} (hd : Summable d)
    (h : ∀ x : ℝ, HasSum (fun k : ℤ => d k * cexp (2 * π * I * k * x)) 0) : d = 0 := by
  have h1 : Summable fun k => d k • (fourier k : C(AddCircle (1 : ℝ), ℂ)) := by
    refine Summable.of_norm (hd.norm.congr fun k => ?_)
    rw [norm_smul, fourier_norm, mul_one]
  have h2 : ∑' k, d k • (fourier k : C(AddCircle (1 : ℝ), ℂ)) = 0 := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      refine ((ContinuousMap.hasSum_apply h1.hasSum (x : AddCircle (1 : ℝ))).unique
        ((h x).congr_fun fun k => ?_))
      simp
  funext k
  let L := innerSL ℂ (fourierLp (T := 1) 2 k) ∘L ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
  have hL (j : ℤ) : L (fourier j) = if k = j then 1 else 0 :=
    (orthonormal_iff_ite.1 (orthonormal_fourier (T := 1))) k j
  have h3 := h1.hasSum.mapL L
  rw [h2, map_zero] at h3
  have h4 := hasSum_single (f := fun j => L (d j • fourier j)) k fun j hj => by
    rw [map_smul, hL, if_neg hj.symm, smul_zero]
  rw [map_smul, hL, if_pos rfl, smul_eq_mul, mul_one] at h4
  exact h4.unique h3

namespace ExponentialFamily

open PowerSeries

variable {J : Type*} {F : ExponentialFamily J}

theorem HasHalfPlaneJump.mono {M : J → J → ℤ → ℂ} {θ : ℝ} {U V : Set ℂ}
    (h : F.HasHalfPlaneJump M θ U) (hV : V ⊆ U) : F.HasHalfPlaneJump M θ V := by
  obtain ⟨after, before, h1, h2⟩ := h
  have h3 {f : PowerSeries ℂ} {θ : ℝ} {G : ℂ → ℂ} (h : f.ContinuesSumsBelow θ U G) :
      f.ContinuesSumsBelow θ V G := by
    obtain ⟨ha, δ, hδ, h⟩ := h
    refine ⟨ha.mono hV, δ, hδ, fun α hα η hη => ?_⟩
    obtain ⟨r, hr, h⟩ := h α hα η hη
    exact ⟨r, hr, fun τ hτ => h τ (hV hτ)⟩
  exact ⟨after, before, fun σ => ⟨h3 (h1 σ).1, h3 (h1 σ).2⟩, fun τ hτ => h2 τ (hV hτ)⟩

/-- The points of a horizontal line in the coordinate `1 / τ` tend to `0`. -/
theorem tendsto_inv_line {z w : ℂ} (hw : ‖w‖ = 1) (hne : ∀ n : ℕ, z + w * n ≠ 0) :
    Tendsto (fun n : ℕ => (z + w * n)⁻¹) atTop (𝓝[≠] 0) := by
  have hlim : Tendsto (fun n : ℕ => ‖z + w * n‖) atTop atTop := by
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) - ‖z‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun n => ?_) h3
    have h4 := norm_sub_norm_le (w * n) (-z)
    rw [norm_neg, norm_mul, hw, one_mul, norm_natCast, sub_neg_eq_add, add_comm _ z] at h4
    exact h4
  exact tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hlim),
      .of_forall fun n => inv_ne_zero (hne n)⟩

/-- Along a horizontal line in the coordinate `1 / τ` the continued sums have the series as their
asymptotic expansion. -/
theorem _root_.PowerSeries.ContinuesSumsBelow.isBigO_sub_sum {f : PowerSeries ℂ} {θ ε R : ℝ}
    (hε : ε * ε = 1) (hs : Real.sin θ = 0) (hc : Real.cos θ = ε) (hR : 0 < R) {G : ℂ → ℂ}
    (h : f.ContinuesSumsBelow θ {τ | R * normSq τ < ε * τ.im} G) {z : ℂ} (hz : R < -(ε * z.im))
    (N : ℕ) : (fun n : ℕ => G (z + ε * n)⁻¹ - ∑ k ∈ Finset.range N, coeff k f * (z + ε * n)⁻¹ ^ k)
      =O[atTop] fun n : ℕ => (z + ε * n)⁻¹ ^ N := by
  obtain ⟨-, δ, hδ, h⟩ := h
  obtain ⟨α, h1, h2⟩ := exists_between (max_lt (sub_lt_self θ hδ) (sub_lt_self θ
    (half_pos Real.pi_pos)))
  have hc0 : 0 < ε * Real.cos α := by
    have h3 := Real.cos_pos_of_mem_Ioo (x := θ - α) ⟨by linarith [Real.pi_pos], by
      linarith [(le_max_right _ _).trans_lt h1]⟩
    rwa [Real.cos_sub, hs, hc, zero_mul, add_zero] at h3
  set c := ε * Real.cos α with hcdef
  obtain ⟨r, hr, h⟩ := h α ⟨(le_max_left _ _).trans_lt h1, h2⟩ (c / 2) (half_pos hc0)
  have him (n : ℕ) : (z + ε * n).im = z.im := by simp
  have hne (n : ℕ) : z + ε * n ≠ 0 := fun h0 => by
    have h3 := him n
    rw [h0, zero_im] at h3
    rw [← h3, mul_zero, neg_zero] at hz
    exact hz.not_gt hR
  have hmem (n : ℕ) : R * normSq (z + ε * n)⁻¹ < ε * ((z + ε * n)⁻¹).im := by
    rw [← lt_mul_im_iff hR.le, neg_div, one_div, inv_inv, neg_im, him, mul_neg]
    exact hz
  have hε1 : ‖(ε : ℂ)‖ = 1 := by
    rw [norm_real, Real.norm_eq_abs]
    nlinarith [abs_mul_abs_self ε, abs_nonneg ε]
  have hτ := tendsto_inv_line hε1 hne
  have hα : ∀ᶠ n : ℕ in atTop,
      c / 2 * ‖(z + ε * n)⁻¹‖ ≤ ((z + ε * n)⁻¹ * Circle.exp (-α) : ℂ).re := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      ((1 + c / 2) * ‖z‖ / (c / 2))] with n hn
    rw [div_le_iff₀ (half_pos hc0)] at hn
    have h3 : 0 < ‖z + ε * n‖ := norm_pos_iff.2 (hne n)
    have h4 : ‖z + ε * n‖ ≤ ‖z‖ + n := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, hε1, one_mul, norm_natCast]
    have h5 : -‖z‖ ≤ z.re * Real.cos α - z.im * Real.sin α := by
      have h6 := (abs_le.1 (abs_re_le_norm (z * Circle.exp α))).1
      rwa [norm_mul, Circle.norm_coe, mul_one, mul_re, LogLaplace.re_circle,
        LogLaplace.im_circle] at h6
    have h6 : (z + ε * n).re = z.re + ε * n := by simp
    rw [LogLaplace.re_mul_circle_neg', inv_re, inv_im, him, h6, norm_inv, normSq_eq_norm_sq]
    have h7 : c / 2 * ‖z + ε * n‖⁻¹ = c / 2 * ‖z + ε * n‖ / ‖z + ε * n‖ ^ 2 := by
      field_simp
    have h8 : (z.re + ε * n) / ‖z + ε * n‖ ^ 2 * Real.cos α +
        -z.im / ‖z + ε * n‖ ^ 2 * Real.sin α =
        (z.re * Real.cos α - z.im * Real.sin α + c * n) / ‖z + ε * n‖ ^ 2 := by
      rw [hcdef]
      ring
    rw [h7, h8]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  refine isBigO_sub_sum_of_hasBorelSumAlong (half_pos hc0) hτ hα ?_ N
  have h3 := (tendsto_nhdsWithin_iff.1 hτ).1.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))
  filter_upwards [hα, h3] with n h4 h5
  exact h _ (hmem n) h5 h4

/-- The leading term of an asymptotic expansion. -/
theorem tendsto_div_pow_of_isBigO {f : PowerSeries ℂ} {H t : ℕ → ℂ}
    (ht : Tendsto t atTop (𝓝[≠] 0)) {m : ℕ} (hm : ∀ k < m, coeff k f = 0)
    (h : (fun n => H n - ∑ k ∈ Finset.range (m + 1), coeff k f * t n ^ k) =O[atTop]
      fun n => t n ^ (m + 1)) : Tendsto (fun n => H n / t n ^ m) atTop (𝓝 (coeff m f)) := by
  obtain ⟨ht1, ht2⟩ := tendsto_nhdsWithin_iff.1 ht
  have h1 (n : ℕ) : ∑ k ∈ Finset.range (m + 1), coeff k f * t n ^ k = coeff m f * t n ^ m := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      rw [hm k (Finset.mem_range.1 hk), zero_mul], zero_add]
  simp only [h1] at h
  refine tendsto_sub_nhds_zero_iff.1 (IsBigO.trans_tendsto ?_ ht1)
  have h2 := h.mul (isBigO_refl (fun n => (t n ^ m)⁻¹) atTop)
  refine h2.congr' (ht2.mono fun n hn => ?_) (ht2.mono fun n hn => ?_)
  · have : t n ≠ 0 := hn
    field_simp
  · have : t n ≠ 0 := hn
    simp only [pow_succ]
    field_simp

section Core

variable {θ ε R : ℝ} {G : J → ℂ → ℂ} {σ : J} {D : J → ℤ → ℂ}

/-- If an exponential sum in the continued sums of independent series vanishes on a horodisc, then
so do its coefficients. -/
theorem eq_zero_of_hasSum_horodisc [Finite J] (hε : |ε| = 1) (hs : Real.sin θ = 0)
    (hc : Real.cos θ = ε) (hR : 0 < R)
    (hF : ∀ b, LinearIndependent ℂ fun j : {j // ∃ k, F.singularPoint b j k = 0} => F.series j)
    (hG : ∀ b, (F.series b).ContinuesSumsBelow θ {τ | R * normSq τ < ε * τ.im} (G b))
    (hD : ∀ τ, R * normSq τ < ε * τ.im → HasSum (fun p : J × ℤ =>
      D p.1 p.2 * cexp (-F.singularPoint σ p.1 p.2 / τ) * G p.1 τ) 0) : D = 0 := by
  classical
  cases nonempty_fintype J
  have hε2 : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  -- the coefficients at a fixed value of `q̃`
  suffices key : ∀ z : ℂ, R < -(ε * z.im) → ∀ b,
      Summable (fun k : ℤ => D b k * cexp (-(2 * π * I * k * z))) ∧
        ∑' k : ℤ, D b k * cexp (-(2 * π * I * k * z)) = 0 by
    funext b k
    let d (k : ℤ) : ℂ := D b k * cexp (-(2 * π * k * (ε * (R + 1))))
    have h1 (x : ℝ) : HasSum (fun k : ℤ => d k * cexp (2 * π * I * k * x)) 0 := by
      have him : (-x + -(ε * (R + 1)) * I : ℂ).im = -(ε * (R + 1)) := by simp
      obtain ⟨h1, h2⟩ := key (-x + -(ε * (R + 1)) * I) (by
        rw [him, mul_neg, neg_neg, ← mul_assoc, hε2, one_mul]
        exact lt_add_one R) b
      refine (h2 ▸ h1.hasSum).congr_fun fun k => ?_
      simp only [d]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      linear_combination (-2 * π * k * (ε * (R + 1))) * I_sq
    have h2 := congrFun (eq_zero_of_forall_hasSum_fourier (by simpa using (h1 0).summable) h1) k
    exact (mul_eq_zero.1 h2).resolve_right (Complex.exp_ne_zero _)
  intro z hz
  obtain ⟨e, he⟩ : ∃ e : ℤ, (e : ℝ) = ε := by
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have hε1 : ‖(ε : ℂ)‖ = 1 := by rwa [norm_real, Real.norm_eq_abs]
  have him (n : ℕ) : (z + ε * n).im = z.im := by simp
  have hne (n : ℕ) : z + ε * n ≠ 0 := fun h0 => by
    have h3 := him n
    rw [h0, zero_im] at h3
    rw [← h3, mul_zero, neg_zero] at hz
    exact hz.not_gt hR
  have hmem (n : ℕ) : R * normSq (z + ε * n)⁻¹ < ε * ((z + ε * n)⁻¹).im := by
    rw [← lt_mul_im_iff hR.le, neg_div, one_div, inv_inv, neg_im, him, mul_neg]
    exact hz
  set t : ℕ → ℂ := fun n => (z + ε * n)⁻¹ with htdef
  have ht : Tendsto t atTop (𝓝[≠] 0) := tendsto_inv_line hε1 hne
  let c (b : J) : ℂ := F.singularPoint σ b 0
  let l (b : J) : ℂ := cexp (-(ε * c b))
  let S (b : J) (k : ℤ) : ℂ := D b k * cexp (-(2 * π * I * k * z))
  have hterm (b : J) (k : ℤ) (n : ℕ) : D b k * cexp (-F.singularPoint σ b k / t n) * G b (t n) =
      cexp (-(c b * z)) * l b ^ n * G b (t n) * S b k := by
    have h1 : F.singularPoint σ b k = c b + 2 * π * I * k := by simp [c, singularPoint]
    have h2 : cexp (-F.singularPoint σ b k / t n) =
        cexp (-(c b * z)) * l b ^ n * cexp (-(2 * π * I * k * z)) := by
      have h3 := Complex.exp_int_mul_two_pi_mul_I (-(k * e * n))
      rw [← mul_one (cexp (-(c b * z)) * l b ^ n * cexp (-(2 * π * I * k * z))), ← h3,
        ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, h1, htdef,
        ← he]
      congr 1
      rw [div_inv_eq_mul]
      push_cast
      ring
    rw [h2]
    ring
  have hO (b : J) (N : ℕ) := (hG b).isBigO_sub_sum hε2 hs hc hR hz N
  -- each member has its own convergent series
  have hS (b : J) : Summable (S b) := by
    have h0 : F.series b ≠ 0 := (hF b).ne_zero ⟨b, 0, by simp [singularPoint]⟩
    have h1 := tendsto_div_pow_of_isBigO ht (m := (F.series b).order.toNat) (fun k hk =>
      coeff_of_lt_order_toNat k hk) (hO b _)
    obtain ⟨n, hn⟩ := (h1.eventually_ne (coeff_order h0)).exists
    have h2 : G b (t n) ≠ 0 := fun h => hn (by rw [h, zero_div])
    have h3 := (hD _ (hmem n)).summable.comp_injective (Prod.mk_right_injective b)
    refine (summable_mul_left_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero (-(c b * z)))
      (pow_ne_zero n (Complex.exp_ne_zero (-(ε * c b))))) h2)).1 (h3.congr fun k => ?_)
    exact hterm b k n
  let Q (b : J) : ℂ := cexp (-(c b * z)) * ∑' k, S b k
  have hQ (n : ℕ) : ∑ b, l b ^ n * (Q b * G b (t n)) = 0 := by
    have h1 := (hD _ (hmem n)).prod_fiberwise
        (g := fun b => l b ^ n * (Q b * G b (t n))) fun b => by
      have h2 : l b ^ n * (Q b * G b (t n)) =
          cexp (-(c b * z)) * l b ^ n * G b (t n) * ∑' k, S b k := by
        simp only [Q]
        ring
      rw [h2]
      exact ((hS b).hasSum.mul_left _).congr_fun fun k => hterm b k n
    exact (hasSum_fintype _).unique h1
  -- members with the same exponential are independent
  let ψ (v : ℂ) : PowerSeries ℂ := ∑ b with l b = v, Q b • F.series b
  let H (v : ℂ) (n : ℕ) : ℂ := ∑ b with l b = v, Q b * G b (t n)
  have hψ (b : J) (h : ψ (l b) = 0) : Q b = 0 := by
    have h1 (j : J) : l j = l b ↔ ∃ k, F.singularPoint b j k = 0 := by
      have h2 (k : ℤ) : F.singularPoint b j k = c j - c b + 2 * π * I * k := by
        simp only [c, singularPoint]
        push_cast
        ring
      have h3 : (e : ℂ) * e = 1 := by
        have h4 : ((e * e : ℤ) : ℝ) = (1 : ℤ) := by
          push_cast
          rw [he, hε2]
        exact_mod_cast Int.cast_injective h4
      have h4 : (ε : ℂ) = e := by
        rw [← he, ofReal_intCast]
      simp only [l, Complex.exp_eq_exp_iff_exists_int, h2, h4]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨e * n, ?_⟩
        push_cast
        linear_combination (-e : ℂ) * hn - (c j - c b) * h3
      · rintro ⟨k, hk⟩
        refine ⟨e * k, ?_⟩
        push_cast
        linear_combination (-e : ℂ) * hk
    have h2 := Fintype.linearIndependent_iff.1 (hF b) (fun j => Q j) (by
      rw [← h]
      exact (Finset.sum_subtype _ (fun j => by simp [h1]) fun j => Q j • F.series j).symm)
    exact h2 ⟨b, (h1 b).1 rfl⟩
  have hΛ := eq_empty_of_sum_pow_mul_eq_zero (Λ := (Finset.univ.image l).filter fun v => ψ v ≠ 0)
    (h := H) (m := fun v => (ψ v).order.toNat) (A := fun v => coeff (ψ v).order.toNat (ψ v))
    (t := t) (C := ‖z‖ + 1) (fun v hv => ?_) (tendsto_nhdsWithin_iff.1 ht).2
    (tendsto_nhdsWithin_iff.1 ht).1 ?_
    (fun v hv => tendsto_div_pow_of_isBigO ht (fun k hk => coeff_of_lt_order_toNat k hk) ?_)
    (fun v hv => coeff_order (Finset.mem_filter.1 hv).2) (.of_forall fun n => ?_)
  · intro b
    have h1 : ψ (l b) = 0 := by
      by_contra h
      have h2 : l b ∈ (Finset.univ.image l).filter fun v => ψ v ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem l (Finset.mem_univ b), h⟩
      rw [hΛ] at h2
      exact Finset.notMem_empty _ h2
    exact ⟨hS b, (mul_eq_zero.1 (hψ b h1)).resolve_left (Complex.exp_ne_zero _)⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv).1
    exact Complex.exp_ne_zero _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [htdef, inv_inv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hε1, one_mul, norm_natCast]
    nlinarith [norm_nonneg z]
  · refine (IsBigO.sum fun b (_ : b ∈ Finset.univ.filter fun b => l b = v) =>
      (hO b ((ψ v).order.toNat + 1)).const_mul_left (Q b)).congr_left fun n => ?_
    simp only [H, ψ, htdef, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, map_sum, map_smul,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  · rw [← hQ n, Finset.sum_filter_of_ne, ← Finset.sum_fiberwise_of_maps_to (fun b hb =>
      Finset.mem_image_of_mem l hb)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]
    · intro v hv h h0
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
      refine h (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_))
      rw [hψ j (by rw [(Finset.mem_filter.1 hj).2, h0]), zero_mul]

end Core

/-- The connection formula across a half-plane determines its coefficients. -/
theorem eq_of_hasHalfPlaneJump_horodisc [Finite J] {θ ε R R' : ℝ} (hε : |ε| = 1)
    (hs : Real.sin θ = 0) (hc : Real.cos θ = ε) (hR : 0 < R) (hR' : 0 < R')
    (hF : ∀ b, LinearIndependent ℂ fun j : {j // ∃ k, F.singularPoint b j k = 0} => F.series j)
    {M M' : J → J → ℤ → ℂ} (h : F.HasHalfPlaneJump M θ {τ | R < ε * (-1 / τ).im})
    (h' : F.HasHalfPlaneJump M' θ {τ | R' < ε * (-1 / τ).im}) : M = M' := by
  set r := max R R' with hr
  have hr0 : 0 < r := hR.trans_le (le_max_left _ _)
  have hU {r' : ℝ} (h0 : 0 < r') (hr' : r' ≤ r) :
      {τ : ℂ | r * normSq τ < ε * τ.im} ⊆ {τ : ℂ | r' < ε * (-1 / τ).im} := fun τ hτ =>
    hr'.trans_lt ((lt_mul_im_iff hr0.le τ).2 hτ)
  obtain ⟨after, before, h1, h2⟩ := h.mono (hU hR (le_max_left _ _))
  obtain ⟨after', before', h1', h2'⟩ := h'.mono (hU hR' (le_max_right _ _))
  have hcos (α : ℝ) (hα : α ∈ Ioo (θ - π / 2) θ) : Real.cos α ≠ 0 := fun h => by
    have h3 := Real.cos_pos_of_mem_Ioo (x := θ - α) ⟨by linarith [hα.2, Real.pi_pos], by
      linarith [hα.1]⟩
    rw [Real.cos_sub, hs, h, zero_mul, mul_zero, add_zero] at h3
    exact h3.false
  have hb (b : J) : EqOn (before b) (before' b) {τ | r * normSq τ < ε * τ.im} :=
    (h1 b).2.eqOn_horodisc hr0 hε hcos (h1' b).2
  have ha (b : J) : EqOn (after b) (after' b) {τ | r * normSq τ < ε * τ.im} :=
    (h1 b).1.eqOn_horodisc hr0 hε (fun α hα => by
      have h3 := hcos (α - π) ⟨by linarith [hα.1], by linarith [hα.2]⟩
      rwa [Real.cos_sub_pi, neg_ne_zero] at h3) (h1' b).1
  funext σ b k
  have h3 := eq_zero_of_hasSum_horodisc hε hs hc hr0 hF (fun b => (h1 b).2) (σ := σ)
    (D := fun b k => M σ b k - M' σ b k) fun τ hτ => by
      have h4 := (h2 τ hτ σ).sub (h2' τ hτ σ)
      rw [ha σ hτ, sub_self] at h4
      refine h4.congr_fun fun p => ?_
      rw [hb p.1 hτ]
      ring
  exact sub_eq_zero.1 (congrFun (congrFun h3 b) k)

variable [Finite J]
  (hF : ∀ b, LinearIndependent ℂ fun j : {j // ∃ k, F.singularPoint b j k = 0} => F.series j)
  {M M' : J → J → ℤ → ℂ}

include hF in
/-- **The automorphism across the upper half-plane is unique**, for a finite family in which members
with the same exponential, up to a power of `q̃`, have linearly independent series. -/
theorem HasUpperHalfPlaneJump.unique (h : F.HasUpperHalfPlaneJump M)
    (h' : F.HasUpperHalfPlaneJump M') : M = M' := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨R', hR', h'⟩ := h'
  exact eq_of_hasHalfPlaneJump_horodisc (ε := 1) (by simp) Real.sin_zero Real.cos_zero hR hR' hF
    (by simpa using h) (by simpa using h')

include hF in
/-- **The automorphism across the lower half-plane is unique**, for a finite family in which members
with the same exponential, up to a power of `q̃`, have linearly independent series. -/
theorem HasLowerHalfPlaneJump.unique (h : F.HasLowerHalfPlaneJump M)
    (h' : F.HasLowerHalfPlaneJump M') : M = M' := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨R', hR', h'⟩ := h'
  exact eq_of_hasHalfPlaneJump_horodisc (ε := -1) (by simp) Real.sin_pi Real.cos_pi hR hR' hF
    (by simpa [lt_neg] using h) (by simpa [lt_neg] using h')

include hF in
/-- **The automorphisms across the half-planes are exactly the Stokes matrices.**  Let the Borel
transforms of a finite family continue to all sectors without singular points and have one
exponential type `A` there, and let `S` be its Stokes constants, of at most exponential growth.
Then `S⁺` and `S⁻` are the only matrices that connect the Borel sums across the two half-planes. -/
theorem IsStokesData.hasHalfPlaneJump_iff {S : J → J → ℤ → ℂ} (hS : F.IsStokesData S) {A B C : ℝ}
    (hA : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
        ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
      ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
        ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
          AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))
    (hSb : ∀ σ σ' k, ‖S σ σ' k‖ ≤ C * Real.exp (B * |(k : ℝ)|)) (M : J → J → ℤ → ℂ) :
    (F.HasUpperHalfPlaneJump M ↔ M = F.upperStokesMatrix S) ∧
      (F.HasLowerHalfPlaneJump M ↔ M = F.lowerStokesMatrix S) := by
  obtain ⟨h1, h2⟩ := hS.hasHalfPlaneJump hA hSb
  exact ⟨⟨fun h => h.unique hF h1, fun h => h ▸ h1⟩, fun h => h.unique hF h2, fun h => h ▸ h2⟩

end ExponentialFamily

end Resurgence
