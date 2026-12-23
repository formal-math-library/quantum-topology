/-
Scalar coefficients which are sums of translates, and the signs of solutions.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.SlowPaths

/-!
# Sums and translates of coefficients, and signs of solutions

## Main results

* `TorusCube.HasRatesAt.add`: the limits of a sum of coefficients are the sums of their limits.
* `TorusCube.HasRatesAt.comp_add`: they do not depend on the beginning of the time.
* `TorusCube.HasRatesAt.exists_neg`, `TorusCube.HasRatesAt.exists_pos`: the sign of the solution for
  a non-negative right side.
* `TorusCube.HasRatesAt.exists_sub`: two such right sides where one unknown is needed.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.TorusCube

namespace HasRatesAt

variable {c h c' h' : ℝ → ℝ} {a b a' b' : ℝ}

/-- Sums of coefficients. -/
theorem add (hr : HasRatesAt c h a b) (hr' : HasRatesAt c' h' a' b') :
    HasRatesAt (fun t => c t + c' t) (fun t => h t * h' t) (a + a') (b + b') where
  contDiff := hr.contDiff.mul hr'.contDiff
  pos t := mul_pos (hr.pos t) (hr'.pos t)
  hasDerivAt t := ((hr.hasDerivAt t).mul (hr'.hasDerivAt t)).congr_deriv (by ring)
  late := by
    obtain ⟨K, hK⟩ := hr.late
    obtain ⟨K', hK'⟩ := hr'.late
    refine ⟨K * K', fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hK t ht
    obtain ⟨h3, h4⟩ := hK' t ht
    have e : Real.exp (-(b + b') * t) = Real.exp (-b * t) * Real.exp (-b' * t) := by
      rw [← Real.exp_add]
      ring_nf
    have p1 := hr.pos t
    have p2 := hr'.pos t
    rw [e]
    constructor
    · exact (mul_le_mul h1 h3 p2.le (p1.le.trans h1)).trans_eq (by ring)
    · exact (mul_le_mul h2 h4 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h2)).trans_eq (by ring)
  early := by
    obtain ⟨K, hK⟩ := hr.early
    obtain ⟨K', hK'⟩ := hr'.early
    refine ⟨K * K', fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hK t ht
    obtain ⟨h3, h4⟩ := hK' t ht
    have e : Real.exp ((a + a') * t) = Real.exp (a * t) * Real.exp (a' * t) := by
      rw [← Real.exp_add]
      ring_nf
    have p1 := hr.pos (-t)
    have p2 := hr'.pos (-t)
    rw [e]
    constructor
    · exact (mul_le_mul h1 h3 p2.le (p1.le.trans h1)).trans_eq (by ring)
    · exact (mul_le_mul h2 h4 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h2)).trans_eq (by ring)

/-- Two-sided bounds from another time on. -/
private theorem exists_bounds {h : ℝ → ℝ} {b : ℝ} (hc : Continuous h) (h0 : ∀ t, 0 < h t)
    (hK : ∃ K, ∀ t, 0 ≤ t → h t ≤ K * Real.exp (-b * t) ∧ Real.exp (-b * t) ≤ K * h t) (τ : ℝ) :
    ∃ K, ∀ t, 0 ≤ t → h (t + τ) ≤ K * Real.exp (-b * t) ∧ Real.exp (-b * t) ≤ K * h (t + τ) := by
  obtain ⟨K, hK⟩ := hK
  have c1 : Continuous fun t => h (t + τ) / Real.exp (-b * t) := by fun_prop (disch := simp)
  have c2 : Continuous fun t => Real.exp (-b * t) / h (t + τ) := by
    fun_prop (disch := exact fun t => (h0 _).ne')
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := |τ|)).exists_bound_of_continuousOn
    (c1.prodMk c2).continuousOn
  refine ⟨max M (K * Real.exp |b * τ|), fun t ht => ?_⟩
  rw [← div_le_iff₀ (Real.exp_pos _), ← div_le_iff₀ (h0 _)]
  rcases le_total t |τ| with h1 | h1
  · have h2 := hM t ⟨ht, h1⟩
    exact ⟨((le_abs_self _).trans ((norm_fst_le _).trans h2)).trans (le_max_left _ _),
      ((le_abs_self _).trans ((norm_snd_le _).trans h2)).trans (le_max_left _ _)⟩
  · obtain ⟨h2, h3⟩ := hK (t + τ) (by linarith [neg_abs_le τ])
    have e : Real.exp (-b * (t + τ)) = Real.exp (-(b * τ)) * Real.exp (-b * t) := by
      rw [← Real.exp_add]
      ring_nf
    have hK0 : 0 ≤ K := by
      have := (Real.exp_pos _).trans_le h3
      exact (pos_of_mul_pos_left this (h0 _).le).le
    rw [e] at h2 h3
    constructor
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ (Real.exp_pos _)]
      refine h2.trans ?_
      rw [← mul_assoc]
      gcongr
      exact neg_le_abs _
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ (h0 _)]
      calc Real.exp (-b * t) = Real.exp (b * τ) * (Real.exp (-(b * τ)) * Real.exp (-b * t)) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp |b * τ| * (K * h (t + τ)) := by
            gcongr
            exact le_abs_self _
        _ = _ := by ring

/-- Another beginning of the time. -/
theorem comp_add (hr : HasRatesAt c h a b) (τ : ℝ) :
    HasRatesAt (fun t => c (t + τ)) (fun t => h (t + τ)) a b where
  contDiff := hr.contDiff.comp (contDiff_id.add contDiff_const)
  pos t := hr.pos _
  hasDerivAt t := (hr.hasDerivAt (t + τ)).comp_add_const t τ
  late := exists_bounds hr.contDiff.continuous hr.pos hr.late τ
  early := by
    have h1 := exists_bounds (h := fun t => h (-t)) (b := -a)
      (hr.contDiff.continuous.comp continuous_neg) (fun t => hr.pos (-t)) (by simpa using hr.early)
      (-τ)
    simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using h1

section Bumps

variable {c h χ : ℝ → ℝ} {a b σ τ : ℝ} (hr : HasRatesAt c h a b) (h0 : ∀ t, 0 ≤ χ t)
include hr h0

private theorem monotone_div {z : ℝ → ℝ} (hz : ∀ t, HasDerivAt z (χ t - c t * z t) t) :
    Monotone fun t => z t / h t :=
  monotone_of_deriv_nonneg (fun t => (hr.hasDerivAt_div hz t).differentiableAt) fun t => by
    rw [(hr.hasDerivAt_div hz t).deriv]
    exact div_nonneg (h0 t) (hr.pos t).le

variable (hχ : IsSlow χ) (h1 : σ < τ)
include hχ h1

/-- Between negative limits, a non-negative right side gives a path which is negative before. -/
theorem exists_neg (ha : a < 0) (hb : b < 0) (h2 : χ τ ≠ 0) :
    ∃ z, IsSlow z ∧ (∀ t, HasDerivAt z (χ t - c t * z t) t) ∧ z σ < 0 := by
  obtain ⟨z, hz, hz'⟩ := hr.exists_isSlow hχ ha.ne hb.ne (.inl ha)
  refine ⟨z, hz, hz', not_le.1 fun h3 => h2 ?_⟩
  have hm := hr.monotone_div h0 hz'
  have h4 : (fun t => z t / h t) =ᶠ[𝓝 τ] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h1] with t ht
    exact le_antisymm (hm.ge_of_tendsto ((hr.tendsto_div_zero hz).1 hb) t)
      ((div_nonneg h3 (hr.pos σ).le).trans (hm ht.le))
  exact (div_eq_zero_iff.1 (((hr.hasDerivAt_div hz' τ).congr_of_eventuallyEq h4.symm).unique
    (hasDerivAt_const τ 0))).resolve_right (hr.pos τ).ne'

/-- Between positive limits, it gives a path which is positive afterwards. -/
theorem exists_pos (ha : 0 < a) (hb : 0 < b) (h2 : χ σ ≠ 0) :
    ∃ z, IsSlow z ∧ (∀ t, HasDerivAt z (χ t - c t * z t) t) ∧ 0 < z τ := by
  obtain ⟨z, hz, hz'⟩ := hr.exists_isSlow hχ ha.ne' hb.ne' (.inr hb)
  refine ⟨z, hz, hz', not_le.1 fun h3 => h2 ?_⟩
  have hm := hr.monotone_div h0 hz'
  have h4 : (fun t => z t / h t) =ᶠ[𝓝 σ] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h1] with t ht
    exact le_antisymm ((hm ht.le).trans (div_nonpos_of_nonpos_of_nonneg h3 (hr.pos τ).le))
      (hm.le_of_tendsto ((hr.tendsto_div_zero hz).2 ha) t)
  exact (div_eq_zero_iff.1 (((hr.hasDerivAt_div hz' σ).congr_of_eventuallyEq h4.symm).unique
    (hasDerivAt_const σ 0))).resolve_right (hr.pos σ).ne'

omit hχ h1 in
/-- Where one unknown is needed, two non-negative right sides differ by a positive factor. -/
theorem exists_sub (ha : 0 < a) (hb : b < 0) (hχ : IsSlow χ) (h2 : χ ≠ 0) {ψ : ℝ → ℝ}
    (hψ : IsSlow ψ) (h3 : ∀ t, 0 ≤ ψ t) (h4 : ψ ≠ 0) :
    ∃ κ z, 0 < κ ∧ IsSlow z ∧ ∀ t, HasDerivAt z (ψ t - κ * χ t - c t * z t) t := by
  obtain ⟨κ, z, hz, hz'⟩ := hr.exists_isSlow_add ha hb hχ h0 h2 hψ
  refine ⟨κ, z, not_le.1 fun hκ => one_ne_zero (α := ℝ) (hr.eq_zero_of_add
    (χ := fun t => ψ t - κ * χ t) ha hb (fun t => ?_) (fun h => h4 ?_) hz
      fun t => (hz' t).congr_deriv (by ring)).1, hz, hz'⟩
  · nlinarith [h0 t, h3 t]
  · funext t
    have := congrFun h t
    exact le_antisymm (by simp only [Pi.zero_apply] at this ⊢; nlinarith [h0 t]) (h3 t)

end Bumps

end HasRatesAt

end FurtherTheory.TorusCube
