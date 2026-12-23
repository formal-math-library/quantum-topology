/-
The factor made of prime forms near a ramification point.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Cut
import Canon.Lemmas.FurtherTheory.PrimeForm

/-!
# The factor made of prime forms near a ramification point

Let `u` be a constant multiple of a real analytic function along a path and along its image, whose
derivative vanishes to first order at the start of the path and nowhere else.  As the starting point
tends to the ramification point, the factor grows like the inverse of the parameter.

## Main results

* `FurtherTheory.exists_tendsto_mul_primeFactor`: the limit of the factor times the parameter is not
  zero.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {φ : ℝ → ℝ} {s : ℝ}

/-- The factor of two paths from points near a ramification point. -/
theorem mul_primeFactor_eq (hs : s ∈ Ioo (0 : ℝ) 1) (hφ : AnalyticOnNhd ℝ φ (Icc 0 1))
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < deriv φ t) {k k' : ℂ} (hk : k ≠ 0) (hk' : k' ≠ 0)
    {R R' M : ℝ → ℝ → ℂ} (hR : Continuous (Function.uncurry R))
    (hR' : Continuous (Function.uncurry R')) {γ δ : ℝ → X}
    (h1 : ∀ t ∈ Ioc (0 : ℝ) 1, formAlong S.du γ t = k * deriv φ t)
    (h1' : ∀ t ∈ Ioc (0 : ℝ) 1, formAlong S.du δ t = k' * deriv φ t)
    (h2 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
      formAlong (fun q => formAlong (S.bergman q) γ b) γ a = (1 / (a - b) ^ 2 : ℝ) + R a b)
    (h2' : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
      formAlong (fun q => formAlong (S.bergman q) δ b) δ a = (1 / (a - b) ^ 2 : ℝ) + R' a b)
    (h3 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
      formAlong (fun q => formAlong (S.bergman q) δ b) γ a = M a b) :
    s * primeFactor S ![cut s γ, cut s δ] =
      Complex.exp ((∫ a in s..1, ∫ b in s..1, M a b) + ((∫ a in s..1, ∫ b in s..1, R a b) +
        ∫ a in s..1, ∫ b in s..1, R' a b) / 2) / (k * k' * (1 - s) ^ 2 * deriv φ 1) *
          ((deriv φ s / s : ℝ) : ℂ)⁻¹ := by
  have hI : ∀ {t}, t ∈ Icc s 1 → t ∈ Ioc (0 : ℝ) 1 := fun ht => ⟨hs.1.trans_le ht.1, ht.2⟩
  have h6 : ∫ a in s..1, ∫ b in s..1, formAlong (fun q => formAlong (S.bergman q) δ b) γ a =
      ∫ a in s..1, ∫ b in s..1, M a b := by
    refine intervalIntegral.integral_congr fun a ha =>
      intervalIntegral.integral_congr fun b hb => ?_
    rw [uIcc_of_le hs.2.le] at ha hb
    exact h3 a (hI ha) b (hI hb)
  have h7 : ∀ {k : ℂ} {R : ℝ → ℝ → ℂ} {γ : ℝ → X}, k ≠ 0 → Continuous (Function.uncurry R) →
      (∀ t ∈ Ioc (0 : ℝ) 1, formAlong S.du γ t = k * deriv φ t) →
      (∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
        formAlong (fun q => formAlong (S.bergman q) γ b) γ a = (1 / (a - b) ^ 2 : ℝ) + R a b) →
      Tendsto (inversePrimeForm S γ s) (𝓝[<] 1) (𝓝 (Complex.exp (((∫ a in s..1, ∫ b in s..1,
        R a b) - (Real.log (deriv φ s * deriv φ 1) : ℝ)) / 2) / (k * ((1 : ℝ) - s)))) :=
    fun hk hR h1 h2 => tendsto_inversePrimeForm_of_pos (u := fun _ => s) (v := id) hs.2
      tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr using
        ⟨hr.1, Icc_subset_Icc_right hr.2.le⟩)
      (hφ.mono fun t ht => Ioc_subset_Icc_self (hI ht)) (fun t ht => hpos t (hI ht)) hk hR
      (fun t ht => h1 t (hI ht)) fun a ha b hb => h2 a (hI ha) b (hI hb)
  rw [primeFactor_cut S hs (h7 hk hR h1 h2) (h7 hk' hR' h1' h2'), h6]
  have hd := hpos s ⟨hs.1, hs.2.le⟩
  have hd1 := hpos 1 ⟨one_pos, le_rfl⟩
  generalize (∫ a in s..1, ∫ b in s..1, M a b) = m
  generalize (∫ a in s..1, ∫ b in s..1, R a b) = r
  generalize (∫ a in s..1, ∫ b in s..1, R' a b) = r'
  rw [div_mul_div_comm, ← Complex.exp_add, show ∀ q : ℂ, (r - q) / 2 + (r' - q) / 2 =
      (r + r') / 2 - q by intro q; ring, Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (mul_pos hd hd1)]
  have c2 : ((deriv φ s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have c3 : ((deriv φ 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd1.ne'
  have c4 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hs.2).ne'
  have c5 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  push_cast
  field_simp

/-- The factor of two paths from a ramification point, times the parameter, has a limit that is not
zero. -/
theorem exists_tendsto_mul_primeFactor (hφ : AnalyticOnNhd ℝ φ (Icc 0 1))
    (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < deriv φ t) (h0 : deriv φ 0 = 0) (h00 : deriv (deriv φ) 0 ≠ 0)
    {k k' : ℂ} (hk : k ≠ 0) (hk' : k' ≠ 0) {R R' M : ℝ → ℝ → ℂ}
    (hR : Continuous (Function.uncurry R)) (hR' : Continuous (Function.uncurry R'))
    (hM : Continuous (Function.uncurry M)) {γ δ : ℝ → X}
    (h1 : ∀ t ∈ Ioc (0 : ℝ) 1, formAlong S.du γ t = k * deriv φ t)
    (h1' : ∀ t ∈ Ioc (0 : ℝ) 1, formAlong S.du δ t = k' * deriv φ t)
    (h2 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
      formAlong (fun q => formAlong (S.bergman q) γ b) γ a = (1 / (a - b) ^ 2 : ℝ) + R a b)
    (h2' : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b →
      formAlong (fun q => formAlong (S.bergman q) δ b) δ a = (1 / (a - b) ^ 2 : ℝ) + R' a b)
    (h3 : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1,
      formAlong (fun q => formAlong (S.bergman q) δ b) γ a = M a b) :
    ∃ C ≠ 0, Tendsto (fun s : ℝ => s * primeFactor S ![cut s γ, cut s δ]) (𝓝[>] 0) (𝓝 C) := by
  have hd1 : ((deriv φ 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos 1 ⟨one_pos, le_rfl⟩).ne'
  have h4 : Tendsto (fun s => deriv φ s / s) (𝓝[>] 0) (𝓝 (deriv (deriv φ) 0)) := by
    have h5 := ((hφ 0 ⟨le_rfl, zero_le_one⟩).deriv.differentiableAt.hasDerivAt).tendsto_slope
    refine (h5.mono_left (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')).congr fun s => ?_
    rw [slope_def_field, h0, sub_zero, sub_zero]
  have h5 : ContinuousAt (fun s : ℝ => Complex.exp ((∫ a in s..1, ∫ b in s..1, M a b) +
      ((∫ a in s..1, ∫ b in s..1, R a b) + ∫ a in s..1, ∫ b in s..1, R' a b) / 2) /
        (k * k' * (1 - s) ^ 2 * deriv φ 1)) 0 := by
    have c0 : Continuous fun s : ℝ => (s, (1 : ℝ)) := by fun_prop
    have c1 := (continuous_integral_square hM).comp c0
    have c2 := (continuous_integral_square hR).comp c0
    have c3 := (continuous_integral_square hR').comp c0
    simp only [Function.comp_def] at c1 c2 c3
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hk, hk', hd1]
  have h6 : ((deriv (deriv φ) 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h00
  refine ⟨_, ?_, ((h5.tendsto.mono_left nhdsWithin_le_nhds).mul
    (((Complex.continuous_ofReal.tendsto _).comp h4).inv₀ h6)).congr' ?_⟩
  · refine mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) ?_) (inv_ne_zero h6)
    simp [hk, hk', hd1]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact (mul_primeFactor_eq hs hφ hpos hk hk' hR hR' h1 h1' h2 h2' h3).symm

end FurtherTheory

end
