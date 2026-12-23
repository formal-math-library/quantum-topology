/-
Harmonic pairs over odd tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.PlanePair
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.SquareSobolev

/-!
# Harmonic pairs over odd tori

Over a torus over which a bundle is odd the covariant derivatives of a section bound the integral of
its fourth power, if the curvature is small.  So a harmonic pair of sections vanishes on the torus,
if the integral of the square of the curvature is small.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.integral_norm_pow_four_le`: the
  inequality of Sobolev.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.eq_zero_of_pair`: harmonic pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {φ : ℝ × ℝ → M} (hφ : F.IsOddTorus φ) (hA : F.IsConnection A)
include hφ hA

/-- The connection and the sections in a frame over the plane. -/
private theorem exists_form : ∃ (V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]),
    ContDiff ℝ ∞ α ∧
      (∀ z v w, ‖formCurvature α z v w‖ = ‖F.curvatureAlong A φ z v w‖) ∧ ∀ f : M → ℍ[ℝ],
        F.IsSmooth f → ContDiff ℝ ∞ (fun z => (V z).symm (f (φ z))) ∧ ∀ z w,
          fderiv ℝ (fun z => (V z).symm (f (φ z))) z w + ⁅α z w, (V z).symm (f (φ z))⁆ =
            (V z).symm (F.covAlong A f φ z w) := by
  obtain ⟨V, -, -, hV, -⟩ := hφ.exists_frame
  obtain ⟨α, hα, hαf, hαc⟩ := hV.exists_form hA hφ.contMDiff
  refine ⟨V, α, hα, fun z v w => by rw [hαc, LinearIsometryEquiv.norm_map], fun f hf =>
    ⟨hV.contDiff_symm_apply fun z k hk => ((hf.contMDiffAt hk).comp z (hφ.contMDiff z)).contDiffAt,
      fun z w => ?_⟩⟩
  obtain ⟨D, hD, h⟩ := (hαf z).exists_hasFDerivAt (hf.isDiffAt _)
  rw [hD.fderiv, h]

variable {f g : M → ℍ[ℝ]} (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0)
include hf hf0

/-- **The inequality of Sobolev** along an odd torus on which the curvature is small. -/
theorem integral_norm_pow_four_le
    (hF : ∫ z in Icc 0 1, ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖ ≤ 1) :
    ∫ z in Icc 0 1, ‖f (φ z)‖ ^ 4 ≤ (5 * ∫ z in Icc 0 1,
      (‖F.covAlong A f φ z (1, 0)‖ ^ 2 + ‖F.covAlong A f φ z (0, 1)‖ ^ 2)) ^ 2 := by
  obtain ⟨V, α, hα, -, hV⟩ := hφ.exists_form hA
  obtain ⟨hu, hdu⟩ := hV f hf
  have hc : Continuous fun z => ‖f (φ z)‖ := hf.continuous_norm.comp hφ.contMDiff.continuous
  have hc1 := continuous_norm_covAlong hA hφ.contMDiff hf (1, 0)
  have hc2 := continuous_norm_covAlong hA hφ.contMDiff hf (0, 1)
  have h1 := setIntegral_sq_le_mul_unitSquare (u := fun z => ‖f (φ z)‖ ^ 2)
    (g := fun z => 2 * (‖f (φ z)‖ * ‖F.covAlong A f φ z (1, 0)‖))
    (h := fun z => 2 * (‖f (φ z)‖ * ‖F.covAlong A f φ z (0, 1)‖)) (hc.pow 2)
    (continuous_const.mul (hc.mul hc1)) (continuous_const.mul (hc.mul hc2)) (fun z => sq_nonneg _)
    (fun x hx s hs y => by
      simpa using norm_sq_le_add_of_form hα hu hdu (0, y) (1, 0) hs hx)
    fun y hy t ht x => by
      simpa using norm_sq_le_add_of_form hα hu hdu (x, 0) (0, 1) ht hy
  have hi {u : ℝ × ℝ → ℝ} (hu : Continuous u) : IntegrableOn u (Icc 0 1) :=
    hu.continuousOn.integrableOn_compact isCompact_Icc
  set D := fun z => ‖F.covAlong A f φ z (1, 0)‖ ^ 2 + ‖F.covAlong A f φ z (0, 1)‖ ^ 2
  have hD : Continuous D := (hc1.pow 2).add (hc2.pow 2)
  have h2 := hφ.integral_norm_sq_le hA hF hf hf0
  have h3 {d : ℝ × ℝ → ℝ} (hd : Continuous d) (hdD : ∀ z, d z ^ 2 ≤ D z) :
      ∫ z in Icc 0 1, (‖f (φ z)‖ ^ 2 + 2 * (‖f (φ z)‖ * d z)) ≤ 5 * ∫ z in Icc 0 1, D z := by
    refine (integral_mono (g := fun z => 2 * ‖f (φ z)‖ ^ 2 + D z) (hi (by fun_prop))
      (hi (by fun_prop)) fun z => ?_).trans ?_
    · change ‖f (φ z)‖ ^ 2 + 2 * (‖f (φ z)‖ * d z) ≤ 2 * ‖f (φ z)‖ ^ 2 + D z
      nlinarith [hdD z, sq_nonneg (‖f (φ z)‖ - d z)]
    · rw [integral_add (hi (by fun_prop)) (hi hD), integral_const_mul]
      linarith
  have h4 := h3 hc1 fun z => le_add_of_nonneg_right (sq_nonneg _)
  have h5 := h3 hc2 fun z => le_add_of_nonneg_left (sq_nonneg _)
  have h6 : 0 ≤ ∫ z in Icc 0 1, D z := integral_nonneg fun z => by positivity
  refine le_trans (le_of_eq (by simp only [← pow_mul])) (h1.trans ?_)
  rw [sq]
  exact mul_le_mul h4 h5 (integral_nonneg fun z => by positivity) (by positivity)

/-- Sections with small covariant derivatives along an odd torus vanish there. -/
private theorem eq_zero_of_integral
    (hF : ∫ z in Icc 0 1, ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖ ≤ 1)
    (h : ∫ z in Icc 0 1,
      (‖F.covAlong A f φ z (1, 0)‖ ^ 2 + ‖F.covAlong A f φ z (0, 1)‖ ^ 2) ≤ 0)
    {z : ℝ × ℝ} (hz : z ∈ Icc 0 1) : f (φ z) = 0 := by
  have hc : Continuous fun z => ‖f (φ z)‖ := hf.continuous_norm.comp hφ.contMDiff.continuous
  have h1 := hφ.integral_norm_sq_le hA hF hf hf0
  have h2 : ∫ z in Icc 0 1, ‖f (φ z)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (integral_nonneg fun z => sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
    ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)] at h2
  have h3 : Icc (0 : ℝ × ℝ) 1 ⊆ closure (interior (Icc 0 1)) := by
    rw [Icc_prod_eq, interior_prod_eq, closure_prod_eq]
    simp
  simpa using Measure.eqOn_of_ae_eq h2 (hc.pow 2).continuousOn continuousOn_const h3 hz

/-- **Harmonic pairs** vanish on an odd torus on which the square of the curvature has a small
integral. -/
theorem eq_zero_of_pair {g : M → ℍ[ℝ]} (hg : F.IsSmooth g) (hg0 : ∀ x, (g x).re = 0) {r : ℝ}
    (hr : 0 < r) (h1 : ∀ z, r • F.covAlong A f φ z (1, 0) = -F.covAlong A g φ z (0, 1))
    (h2 : ∀ z, F.covAlong A f φ z (0, 1) = r • F.covAlong A g φ z (1, 0))
    (hF : 100 * (r + r⁻¹) ^ 2 * ∫ z in Icc 0 1, ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖ ^ 2 < 1)
    {z : ℝ × ℝ} (hz : z ∈ Icc 0 1) : f (φ z) = 0 ∧ g (φ z) = 0 := by
  have hi {u : ℝ × ℝ → ℝ} (hu : Continuous u) : IntegrableOn u (Icc 0 1) :=
    hu.continuousOn.integrableOn_compact isCompact_Icc
  have hcf : Continuous fun z => ‖f (φ z)‖ := hf.continuous_norm.comp hφ.contMDiff.continuous
  have hcg : Continuous fun z => ‖g (φ z)‖ := hg.continuous_norm.comp hφ.contMDiff.continuous
  have hc1 := continuous_norm_covAlong hA hφ.contMDiff hf (1, 0)
  have hc2 := continuous_norm_covAlong hA hφ.contMDiff hf (0, 1)
  have hcF := continuous_norm_curvatureAlong hA hφ.contMDiff (1, 0) (0, 1)
  set κ := r + r⁻¹
  set K := fun z => ‖F.curvatureAlong A φ z (1, 0) (0, 1)‖
  set P := fun z => r * ‖F.covAlong A f φ z (1, 0)‖ ^ 2 + r⁻¹ * ‖F.covAlong A f φ z (0, 1)‖ ^ 2
  have hP : Continuous P := by fun_prop
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hκ : 0 < κ := add_pos hr hr'
  -- the curvature is small
  have hK : ∫ z in Icc 0 1, K z ≤ 1 := by
    have h3 : ∫ z in Icc 0 1, K z ≤ ∫ z in Icc 0 1, (2⁻¹ + 2⁻¹ * K z ^ 2) :=
      integral_mono (hi hcF) (hi (by fun_prop)) fun z => by
        change K z ≤ 2⁻¹ + 2⁻¹ * K z ^ 2
        nlinarith [sq_nonneg (K z - 1)]
    have h4 : 0 ≤ ∫ z in Icc 0 1, K z ^ 2 := integral_nonneg fun z => sq_nonneg _
    rw [integral_add (hi continuous_const) (hi (by fun_prop)), integral_const_mul,
      setIntegral_const, measureReal_def, volume_unitSquare, ENNReal.toReal_one, one_smul] at h3
    have h5 : 4 ≤ κ ^ 2 := by nlinarith [sq_nonneg (r - r⁻¹)]
    nlinarith
  -- the covariant derivatives of both sections
  have hκP (z : ℝ × ℝ) : κ * P z =
      ‖F.covAlong A f φ z (1, 0)‖ ^ 2 + ‖F.covAlong A f φ z (0, 1)‖ ^ 2 +
        ((r * ‖F.covAlong A f φ z (1, 0)‖) ^ 2 + (r⁻¹ * ‖F.covAlong A f φ z (0, 1)‖) ^ 2) := by
    simp only [κ, P]
    linear_combination
      (‖F.covAlong A f φ z (1, 0)‖ ^ 2 + ‖F.covAlong A f φ z (0, 1)‖ ^ 2) * hrr
  have hD1 (z : ℝ × ℝ) : ‖F.covAlong A f φ z (1, 0)‖ ^ 2 + ‖F.covAlong A f φ z (0, 1)‖ ^ 2 ≤
      κ * P z := by
    rw [hκP]
    exact le_add_of_nonneg_right (by positivity)
  have hD2 (z : ℝ × ℝ) : ‖F.covAlong A g φ z (1, 0)‖ ^ 2 + ‖F.covAlong A g φ z (0, 1)‖ ^ 2 ≤
      κ * P z := by
    have h3 : ‖F.covAlong A g φ z (1, 0)‖ = r⁻¹ * ‖F.covAlong A f φ z (0, 1)‖ := by
      rw [h2, norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne']
    have h4 : ‖F.covAlong A g φ z (0, 1)‖ = r * ‖F.covAlong A f φ z (1, 0)‖ := by
      rw [← norm_neg, ← h1, norm_smul, Real.norm_of_nonneg hr.le]
    rw [hκP, h3, h4, add_comm (_ ^ 2)]
    exact le_add_of_nonneg_left (by positivity)
  have hD {s : M → ℍ[ℝ]} (hs : F.IsSmooth s) (h : ∀ z, ‖F.covAlong A s φ z (1, 0)‖ ^ 2 +
      ‖F.covAlong A s φ z (0, 1)‖ ^ 2 ≤ κ * P z) : ∫ z in Icc 0 1,
        (‖F.covAlong A s φ z (1, 0)‖ ^ 2 + ‖F.covAlong A s φ z (0, 1)‖ ^ 2) ≤
          κ * ∫ z in Icc 0 1, P z := by
    have h3 := continuous_norm_covAlong hA hφ.contMDiff hs (1, 0)
    have h4 := continuous_norm_covAlong hA hφ.contMDiff hs (0, 1)
    rw [← integral_const_mul]
    exact integral_mono (hi (by fun_prop)) (hi (by fun_prop)) h
  -- the identity of the pair
  have hpair : ∫ z in Icc 0 1, P z ≤ ∫ z in Icc 0 1, 2 * (K z * (‖f (φ z)‖ * ‖g (φ z)‖)) := by
    obtain ⟨V, α, hα, hαc, hV⟩ := hφ.exists_form hA
    have hd := hφ.contMDiff.mdifferentiable (by simp)
    have h3 := setIntegral_norm_sq_le_of_pair hα (hV f hf).1 (hV f hf).2 (hV g hg).1 (hV g hg).2
      (fun t => ?_) (fun s => ?_) hr (fun z => ?_) fun z => ?_
    · simpa only [LinearIsometryEquiv.norm_map, hαc] using h3
    · rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
      have h4 := covAlong_add (F := F) (A := A) (f := f) hφ.apply_add_left hd (0, t) (0, 1)
      have h5 := hφ.apply_add_left (0, t)
      rw [Prod.mk_add_mk, zero_add, add_zero] at h4 h5
      rw [h4, h5]
    · rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
      have h4 := covAlong_add (F := F) (A := A) (f := f) hφ.apply_add_right hd (s, 0) (1, 0)
      have h5 := hφ.apply_add_right (s, 0)
      rw [Prod.mk_add_mk, zero_add, add_zero] at h4 h5
      rw [h4, h5]
    · rw [← map_smul, h1, map_neg]
    · rw [← map_smul, h2]
  have h0 : ∫ z in Icc 0 1, P z = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (integral_nonneg fun z => by positivity)
    set e := ∫ z in Icc 0 1, P z
    have h4 {s : M → ℍ[ℝ]} (hs : F.IsSmooth s) (hs0 : ∀ x, (s x).re = 0)
        (h : ∀ z, ‖F.covAlong A s φ z (1, 0)‖ ^ 2 + ‖F.covAlong A s φ z (0, 1)‖ ^ 2 ≤ κ * P z) :
        ∫ z in Icc 0 1, ‖s (φ z)‖ ^ 4 ≤ 25 * (κ * e) ^ 2 := by
      refine (hφ.integral_norm_pow_four_le hA hs hs0 hK).trans ?_
      rw [mul_pow]
      norm_num
      exact pow_le_pow_left₀ (integral_nonneg fun z => by positivity) (hD hs h) 2
    set t := 50 * κ ^ 2 * e
    have ht : 0 < t := by positivity
    have h5 : ∫ z in Icc 0 1, 2 * (K z * (‖f (φ z)‖ * ‖g (φ z)‖)) ≤
        ∫ z in Icc 0 1, (t * K z ^ 2 + (2 * t)⁻¹ * (‖f (φ z)‖ ^ 4 + ‖g (φ z)‖ ^ 4)) := by
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun z => ?_
      have h6 : t * K z ^ 2 + (2 * t)⁻¹ * (‖f (φ z)‖ ^ 4 + ‖g (φ z)‖ ^ 4) -
          2 * (K z * (‖f (φ z)‖ * ‖g (φ z)‖)) = t⁻¹ * (t * K z - ‖f (φ z)‖ * ‖g (φ z)‖) ^ 2 +
            (2 * t)⁻¹ * (‖f (φ z)‖ ^ 2 - ‖g (φ z)‖ ^ 2) ^ 2 := by
        field_simp
        ring
      exact sub_nonneg.1 (h6.symm ▸ by positivity)
    have h6 : ∫ z in Icc 0 1, (t * K z ^ 2 + (2 * t)⁻¹ * (‖f (φ z)‖ ^ 4 + ‖g (φ z)‖ ^ 4)) =
        t * (∫ z in Icc 0 1, K z ^ 2) + (2 * t)⁻¹ *
          ((∫ z in Icc 0 1, ‖f (φ z)‖ ^ 4) + ∫ z in Icc 0 1, ‖g (φ z)‖ ^ 4) := by
      rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
        integral_const_mul, integral_add (hi (by fun_prop)) (hi (by fun_prop))]
    have h7 := mul_le_mul_of_nonneg_left (add_le_add (h4 hf hf0 hD1) (h4 hg hg0 hD2))
      (inv_nonneg.2 (by positivity : 0 ≤ 2 * t))
    have h8 : (2 * t)⁻¹ * (25 * (κ * e) ^ 2 + 25 * (κ * e) ^ 2) = 1 / 2 * e := by
      simp only [t]
      field_simp
      norm_num
    have h9 : 1 / 2 * e ≤ 50 * κ ^ 2 * (∫ z in Icc 0 1, K z ^ 2) * e := by
      have : 50 * κ ^ 2 * (∫ z in Icc 0 1, K z ^ 2) * e = t * ∫ z in Icc 0 1, K z ^ 2 := by
        simp only [t]
        ring
      linarith
    linarith [le_of_mul_le_mul_right h9 hlt]
  have h3 := hD hf hD1
  have h4 := hD hg hD2
  rw [h0, mul_zero] at h3 h4
  exact ⟨hφ.eq_zero_of_integral hA hf hf0 hK h3 hz, hφ.eq_zero_of_integral hA hg hg0 hK h4 hz⟩

end FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus
