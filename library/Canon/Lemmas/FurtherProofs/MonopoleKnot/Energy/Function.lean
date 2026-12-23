/-
The function of a tame perturbation is small compared with the energy of a slice.
-/
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.HodgeBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.SeibergWitten.AreaPrimitive

/-!
# The function of a tame perturbation

Every pair on a closed three-manifold is gauge equivalent to one whose one-form is bounded by the
curvature in square mean.  The function of a tame perturbation is gauge invariant and its gradient
grows at most linearly in the spinor, so it is bounded by a small multiple of the square of the
curvature and a multiple of the square of the spinor.

## Main results

* `FurtherProofs.MonopoleKnot.exists_gaugeField_le`: the gauge transformation.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_gaugeField_sq_le`: pairs are bounded by the
  curvature and the spinor.
* `FurtherProofs.MonopoleKnot.exists_abs_sub_apply_zero_le`: the bound for functions with a
  gradient of linear growth.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_abs_functional_sub_le`: the bound for the function
  of a tame perturbation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer Manifold.FrameHodge

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Gauge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)

include hu0 in
/-- **A gauge transformation** after which the one-form is bounded by its exterior derivative. -/
theorem exists_gaugeField_le : ∃ C, 0 ≤ C ∧ ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
    ∃ g ∈ gaugeGroup Y, ∫ y, ∑ k, (gaugeField he u g x).1 y k ^ 2 ∂frameVolume e ≤
      C * (1 + ∫ y, ∑ k, frameCurl he (fun i y => x.1 y i) k y ^ 2 ∂frameVolume e) := by
  obtain ⟨C, hC⟩ := exists_hodge_le he
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨R, hR⟩ := exists_bound_sub_angular he hh horth hexp
  set D := ∫ y, ∑ k, ∑ j, h j y k ^ 2 ∂frameVolume e
  have hD : 0 ≤ D := integral_nonneg fun y => by positivity
  refine ⟨2 * |C| + 2 * (n * (4 * Real.pi * R) ^ 2 * D), by positivity, fun x hx => ?_⟩
  obtain ⟨f, η, b, hf, hη, hb, hsum, hle⟩ := hC x.1 hx.1
  set w : Fin n → ℝ := fun k => ∫ x, ∑ i, η x i * h k x i ∂frameVolume e
  obtain ⟨l, ⟨F, hF, hF1, hFl⟩, hlR⟩ := hR ((4 * Real.pi)⁻¹ • w)
  have hF' : F ∈ gaugeGroup Y := ⟨hF, hF1⟩
  have hg := exp_mem_gaugeGroup hf (1 / 2)
  refine ⟨_, mul_mem_gaugeGroup hg hF', ?_⟩
  rw [← gaugeField_gaugeField hu0 hF' hg, gaugeField_exp hf]
  -- the one-form of the transform
  set v : Fin n → ℝ := (4 * Real.pi) • ((4 * Real.pi)⁻¹ • w - l) with hv
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hform (y : Y) (k : Fin 3) : (gaugeField he u F (orbitPath he u x f (1 / 2))).1 y k =
      b y k + ∑ j, v j * h j y k := by
    have h1 : ((F y)⁻¹ * frameDeriv e k F y).im = 2 * Real.pi * ∑ j, l j * h j y k := by
      rw [← hFl y k, angularForm_apply_frame, inv_eq_conj hF', mul_inv_cancel_left₀ (by positivity)]
    have h2 : η y k = ∑ j, w j * h j y k := by
      have h3 := congrFun (congrFun (hexp η hη) y) k
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h3
    have h3 : ∑ j, v j * h j y k = ∑ j, w j * h j y k - 4 * Real.pi * ∑ j, l j * h j y k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
    simp only [gaugeField, orbitPath, h1, h3, hsum, h2]
    ring
  have hvR : ∑ j, v j ^ 2 ≤ n * (4 * Real.pi * R) ^ 2 := by
    have h1 : ‖v‖ ≤ 4 * Real.pi * R := by
      rw [hv, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hlR (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => sq_le_sq.2
      (((norm_le_pi_norm v j).trans h1).trans (le_abs_self _))).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hhc (j : Fin n) (k : Fin 3) : Continuous fun y => h j y k :=
    (continuous_apply k).comp (contMDiff_and_signature_eq_zero (hh j)).1.continuous
  have i1 : Integrable (fun y => ∑ k, b y k ^ 2) (frameVolume e) := integrable_frameVolume he
    (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hb.continuous).pow 2)
  have i2 : Integrable (fun y => ∑ k, ∑ j, h j y k ^ 2) (frameVolume e) :=
    integrable_frameVolume he (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ =>
      (hhc j k).pow 2)
  have h1 := integral_mono_of_nonneg (μ := frameVolume e)
    (f := fun y => ∑ k, (gaugeField he u F (orbitPath he u x f (1 / 2))).1 y k ^ 2)
    (ae_of_all _ fun y => Finset.sum_nonneg fun k _ => sq_nonneg _)
    ((i1.const_mul 2).add (i2.const_mul (2 * (n * (4 * Real.pi * R) ^ 2)))) (ae_of_all _ fun y => by
      simp only [hform, Pi.add_apply, Finset.mul_sum (f := fun k => b y k ^ 2),
        Finset.mul_sum (f := fun k => ∑ j, h j y k ^ 2), ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have h2 := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v fun j => h j y k).trans
        (mul_le_mul_of_nonneg_right hvR (Finset.sum_nonneg fun j _ => sq_nonneg (h j y k)))
      linarith [sq_nonneg (b y k - ∑ j, v j * h j y k)])
  rw [integral_add' (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul] at h1
  set X := ∫ y, ∑ k, frameCurl he (fun i y => x.1 y i) k y ^ 2 ∂frameVolume e
  have hX : 0 ≤ X := integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h3 := hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hX)
  have h4 : 0 ≤ 2 * (n * (4 * Real.pi * R) ^ 2 * D) * X := by positivity
  have h5 := abs_nonneg C
  linarith

include hu0 in
/-- **Every pair is bounded by its curvature** and its spinor after a gauge transformation. -/
theorem exists_fieldNorm_gaugeField_sq_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) :
    ∃ C, 0 ≤ C ∧ ∀ x : MonopoleFloer.Field Y, IsSmoothField x → ∃ g ∈ gaugeGroup Y,
      fieldNorm e 0 (gaugeField he u g x) ^ 2 ≤ ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e +
        C * (1 + ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e) := by
  obtain ⟨K, hK, hg⟩ := exists_gaugeField_le he hu0
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  -- the area form of the sphere
  set A := ∫ y, ∑ k : Fin 3, SeibergWitten.areaComponent e (SeibergWitten.direction he u)
    (k + 1) (k + 2) y ^ 2 ∂frameVolume e
  have hA : 0 ≤ A := integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  refine ⟨K * (2 + 2 * A), by positivity, fun x hx => ?_⟩
  obtain ⟨g, hgY, hgx⟩ := hg x hx
  refine ⟨g, hgY, ?_⟩
  set x' := gaugeField he u g x
  have hx' : IsSmoothField x' := isSmoothField_gaugeField hdir hgY hx
  have hn (y : Y) : ‖x'.2 y‖ = ‖x.2 y‖ :=
    SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
      (hgY.2 y) _
  set X := ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e
  have hX : 0 ≤ X := integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  -- the exterior derivative and the curvature
  have hz : IsSmoothFamily fun _ : ℝ => x := ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩
  have h1 : ∫ y, ∑ k, frameCurl he (fun i y => x.1 y i) k y ^ 2 ∂frameVolume e ≤
      2 * X + 2 * A := by
    have i1 : Integrable (fun y => ∑ k, starCurvature he u x.1 y k ^ 2) (frameVolume e) :=
      integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
        ((contMDiff_starCurvature_family he hdir hz k).continuous.comp
          (Continuous.prodMk_right (0 : ℝ))).pow 2)
    have i2 : Integrable (fun y => ∑ k : Fin 3, SeibergWitten.areaComponent e
        (SeibergWitten.direction he u) (k + 1) (k + 2) y ^ 2) (frameVolume e) :=
      integrable_frameVolume he (continuous_finsetSum _ fun k _ =>
        (SeibergWitten.contMDiff_areaComponent he hdir _ _).continuous.pow 2)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun k _ => sq_nonneg _)
      ((i1.const_mul 2).add (i2.const_mul 2)) (ae_of_all _ fun y => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h : starCurvature he u x.1 y k = frameCurl he (fun i y => x.1 y i) k y -
      SeibergWitten.areaComponent e (SeibergWitten.direction he u) (k + 1) (k + 2) y := rfl
    rw [h]
    nlinarith [sq_nonneg (frameCurl he (fun i y => x.1 y i) k y -
      2 * SeibergWitten.areaComponent e (SeibergWitten.direction he u) (k + 1) (k + 2) y)]
  have i1 : Integrable (fun y => ‖x'.2 y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hx'.2.continuous.norm.pow 2)
  have i2 : Integrable (fun y => ∑ i, x'.1 y i ^ 2) (frameVolume e) := integrable_frameVolume he
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx'.1.continuous).pow 2)
  rw [fieldNorm_zero_sq, integral_add i1 i2]
  simp only [hn]
  refine add_le_add_right (hgx.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  nlinarith

omit [T2Space Y] in
include he in
/-- The scalar product of two fields is bounded by their squares. -/
private theorem abs_fieldInner_le {a b : MonopoleFloer.Field Y} (ha : IsSmoothField a)
    (hb : IsSmoothField b) {δ : ℝ} (hδ : 0 < δ) :
    |fieldInner e a b| ≤ δ⁻¹ * fieldNorm e 0 a ^ 2 + δ * fieldNorm e 0 b ^ 2 := by
  have hi {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      Integrable (fun y => ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) (frameVolume e) :=
    integrable_frameVolume he ((hx.2.continuous.norm.fun_pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2))
  have key (p q : ℝ) : |p * q| ≤ δ⁻¹ * p ^ 2 + δ * q ^ 2 := by
    have h1 : δ⁻¹ * (|p| - δ * |q|) ^ 2 = δ⁻¹ * p ^ 2 + δ * q ^ 2 - 2 * |p * q| := by
      rw [abs_mul, ← sq_abs p, ← sq_abs q]
      field_simp
      ring
    have h2 : 0 ≤ δ⁻¹ * (|p| - δ * |q|) ^ 2 := by positivity
    linarith [abs_nonneg (p * q)]
  have hm : |fieldInner e a b| ≤ ∫ y, (δ⁻¹ * (‖a.2 y‖ ^ 2 + ∑ i, a.1 y i ^ 2) +
      δ * (‖b.2 y‖ ^ 2 + ∑ i, b.1 y i ^ 2)) ∂frameVolume e := by
    rw [fieldInner, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((hi ha).const_mul δ⁻¹).add ((hi hb).const_mul δ))
      (ae_of_all _ fun y => ?_)
    have h1 := (abs_real_inner_le_norm (a.2 y) (b.2 y)).trans ((le_abs_self _).trans
      (key ‖a.2 y‖ ‖b.2 y‖))
    have h2 (i : Fin 3) := abs_le.1 (key (a.1 y i) (b.1 y i))
    have h3 (i : Fin 3) : 0 ≤ δ⁻¹ * a.1 y i ^ 2 + δ * b.1 y i ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_le, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    constructor <;> linarith [abs_le.1 h1, h2 0, h2 1, h2 2, h3 0, h3 1, h3 2]
  rwa [integral_add ((hi ha).const_mul _) ((hi hb).const_mul _), integral_const_mul,
    integral_const_mul, ← fieldNorm_zero_sq, ← fieldNorm_zero_sq] at hm

include hu0 in
/-- **Functions with a gradient of linear growth** in the spinor are small compared with the square
of the curvature if they are gauge invariant, with constants that depend on the growth alone. -/
theorem exists_abs_sub_apply_zero_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ (f : MonopoleFloer.Field Y → ℝ) (q : MonopoleFloer.Field Y →
        MonopoleFloer.Field Y),
      (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x) →
      IsGradientOf e f q → (∀ x, IsSmoothField x → IsSmoothField (q x)) →
      (∀ x, IsSmoothField x →
        fieldNorm e 0 (q x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) →
      ∀ x, IsSmoothField x →
        |f x - f 0| ≤ ε * ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e +
          C * (1 + ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) := by
  obtain ⟨K, hK, hg⟩ := exists_fieldNorm_gaugeField_sq_le he hu0 hu
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  set δ := ε / (K + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : δ * K ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨δ⁻¹ * (2 * B ^ 2) + δ + δ * K, by positivity, fun f q hf hfq hq hB x hx => ?_⟩
  obtain ⟨g, hgY, h2⟩ := hg x hx
  set x' := gaugeField he u g x
  have hx' : IsSmoothField x' := isSmoothField_gaugeField hdir hgY hx
  have hn (y : Y) : ‖x'.2 y‖ = ‖x.2 y‖ :=
    SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
      (hgY.2 y) _
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  set X := ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e
  have h3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |fieldInner e (q (0 + s • x')) x'| ≤ δ⁻¹ * (2 * B ^ 2 * (1 + N)) +
        δ * (N + K * (1 + X)) := by
    have h0 : IsSmoothField (0 + s • x') :=
      isSmoothField_add_smul ⟨contMDiff_const, contMDiff_const⟩ hx' s
    refine (abs_fieldInner_le he (hq _ h0) hx' hδ0).trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left h2 hδ0.le))
    have h5 : ∫ y, ‖(0 + s • x').2 y‖ ^ 2 ∂frameVolume e = s ^ 2 * N := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [norm_smul, mul_pow, hn]
    have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB _ h0) 2
    rw [h5] at h6
    have h7 : s ^ 2 * N ≤ N := mul_le_of_le_one_left hN (pow_le_one₀ hs.1 hs.2)
    have h8 : (√(s ^ 2 * N) + 1) ^ 2 ≤ 2 * (1 + N) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ s ^ 2 * N by positivity), sq_nonneg (√(s ^ 2 * N) - 1)]
    calc fieldNorm e 0 (q (0 + s • x')) ^ 2 ≤ B ^ 2 * (√(s ^ 2 * N) + 1) ^ 2 := by
          rwa [← mul_pow]
      _ ≤ B ^ 2 * (2 * (1 + N)) := mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
      _ = _ := by ring
  have h4 : |f x' - f 0| ≤ δ⁻¹ * (2 * B ^ 2 * (1 + N)) + δ * (N + K * (1 + X)) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s _ => (hfq.hasDerivAt_line ⟨contMDiff_const, contMDiff_const⟩ hx' s).hasDerivWithinAt)
      fun s hs => h3 s (Ico_subset_Icc_self hs)
    simpa using h
  have hX : 0 ≤ X := integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have h5 := mul_le_mul_of_nonneg_right hδK hX
  have h7 : 0 ≤ δ * K * N := by positivity
  rw [← hf g hgY x hx]
  linarith

end Gauge

/-- **The function of a tame perturbation** is small compared with the energy of a slice. -/
theorem SliceDatum.exists_abs_functional_sub_le (D : SliceDatum) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ x, IsSmoothField x →
      |D.functional x - chernSimonsDirac D.isLocalFrameOn D.field x| ≤
        ε * ∫ y, ∑ k, starCurvature D.isLocalFrameOn D.field x.1 y k ^ 2 ∂frameVolume D.frame +
          C * (1 + ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := by
  obtain ⟨B, hB⟩ := D.isTame.linear_bound
  have h := D.isTame.exists_gradient.choose_spec
  obtain ⟨C, hC0, hC⟩ := exists_abs_sub_apply_zero_le D.isLocalFrameOn D.field_ne_zero
    D.contMDiff_field B hε
  set f := D.isTame.exists_gradient.choose
  refine ⟨C + |f 0|, fun x hx => ?_⟩
  rw [SliceDatum.functional, add_sub_cancel_left]
  have h1 := hC f _ h.1 h.2 (fun x hx => isSmoothField_apply D.isTame.smooth hx) hB x hx
  have h2 : 0 ≤ |f 0| * ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame :=
    mul_nonneg (abs_nonneg _) (integral_nonneg fun y => sq_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

end FurtherProofs.MonopoleKnot
