/-
Gauge transformations with nearly the same effect on a connection with a gap stay close to each
other along an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.EndGap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The drift of gauge transformations along a neck

On an end let the slices of a connection have a gap.  If two gauge transformations carry it nearly
to the same connection on a long part of the end, and if they are close to each other at one time,
then they are close to each other at all times, and none of them is close to minus the other.  The
length of the part does not matter.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.lintegral_sub_pow_le`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- The distances of a unit quaternion from `1` and from its conjugate. -/
private theorem norm_sub_one_pow {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    ‖q - 1‖ ^ 4 = 4 * (1 - q.re) ^ 2 ∧ ‖q - star q‖ ^ 2 = 4 * (1 - q.re ^ 2) ∧ |q.re| ≤ 1 := by
  have h1 (b : ℍ[ℝ]) : ‖b‖ ^ 2 = b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 := h1 q
  have h3 := h1 (q - 1)
  have h4 := h1 (q - star q)
  rw [hq] at h2
  simp only [Quaternion.re_sub, Quaternion.re_one, Quaternion.imI_sub, Quaternion.imI_one,
    Quaternion.imJ_sub, Quaternion.imJ_one, Quaternion.imK_sub, Quaternion.imK_one,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at h3 h4
  refine ⟨?_, by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have h5 : ‖q - 1‖ ^ 2 = 2 * (1 - q.re) := by nlinarith
  rw [show 4 = 2 * 2 from rfl, pow_mul, h5]
  ring

/-- The change of a function between two times. -/
private theorem enorm_sub_le_setLIntegral {f : ℝ → ℝ} {a b s t : ℝ}
    (hf : ∀ t ∈ Ioo a b, ContDiffAt ℝ 1 f t) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ‖f t - f s‖ₑ ≤ ∫⁻ r in Ioo a b, ‖_root_.deriv f r‖ₑ := by
  wlog h : s ≤ t generalizing s t
  · rw [enorm_sub_rev]
    exact this ht hs (not_le.1 h).le
  have h1 : Icc s t ⊆ Ioo a b := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
  exact (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
    (fun r hr => (hf r (h1 hr)).contDiffWithinAt) h).trans (lintegral_mono_set h1)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ}

/-- Sections of a cylinder are smooth functions of the time. -/
private theorem contDiffAt_line {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] {T : MetricFrame J N n} {F : QuaternionBundle T} {w : ℝ × N → ℍ[ℝ]}
    {p : ℝ × N} (hw : F.cylinder.IsSmoothAt w p) : ContDiffAt ℝ ∞ (fun t => w (t, p.2)) p.1 := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun t => F.turn (T.cylinder.index p) p.2 (w (t, p.2))) p.1 :=
    ContMDiffAt.comp (f := fun t : ℝ => (t, p.2)) p.1 hw (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 := (F.turn (T.cylinder.index p) p.2).symm.contDiff.contDiffAt.comp p.1 h1.contDiffAt
  simpa [Function.comp_def] using h2

/-- The potential of the drift and its derivative. -/
private theorem abs_deriv_potential_le {w : ℝ → ℍ[ℝ]} {t : ℝ} (hw : ContDiffAt ℝ ∞ w t)
    (hw1 : ‖w t‖ = 1) :
    ContDiffAt ℝ 1 (fun t => (1 - (w t).re) ^ 2 * (2 + (w t).re) * (4 / 3)) t ∧
      |_root_.deriv (fun t => (1 - (w t).re) ^ 2 * (2 + (w t).re) * (4 / 3)) t| ≤
        ‖w t - star (w t)‖ ^ 2 + (_root_.deriv w t).re ^ 2 := by
  let R : ℍ[ℝ] →L[ℝ] ℝ :=
    ⟨show ℍ[ℝ] →ₗ[ℝ] ℝ from QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  have h0 : HasDerivAt (fun t => (w t).re) (_root_.deriv w t).re t :=
    (R.hasFDerivAt (x := w t)).comp_hasDerivAt t (hw.differentiableAt (by simp)).hasDerivAt
  have h1 : ContDiffAt ℝ 1 (fun t => (w t).re) t :=
    (R.contDiff.contDiffAt.comp t hw).of_le (by simp)
  refine ⟨(((contDiffAt_const.sub h1).pow 2).mul (contDiffAt_const.add h1)).mul contDiffAt_const,
    ?_⟩
  have h2 := ((((hasDerivAt_const t (1 : ℝ)).sub h0).pow 2).mul
    ((hasDerivAt_const t (2 : ℝ)).add h0)).mul_const (4 / 3)
  obtain ⟨-, h3, h4⟩ := norm_sub_one_pow hw1
  have h5 := abs_le.1 h4
  have h6 : _root_.deriv (fun t => (1 - (w t).re) ^ 2 * (2 + (w t).re) * (4 / 3)) t =
      -(‖w t - star (w t)‖ ^ 2 * (_root_.deriv w t).re) := by
    refine Eq.trans h2.deriv ?_
    rw [h3]
    simp
    ring
  have h7 : ‖w t - star (w t)‖ ^ 2 ≤ 4 := by nlinarith
  rw [h6, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs (_root_.deriv w t).re]
  nlinarith [sq_nonneg (‖w t - star (w t)‖ - |(_root_.deriv w t).re|), norm_nonneg
    (w t - star (w t)), abs_nonneg (_root_.deriv w t).re]

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M (n + 1)} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {q : M → ℍ[ℝ]}

/-- The drift of one gauge transformation. -/
private theorem lintegral_sub_one_pow_le {e : T.End J} {F' : QuaternionBundle e.frame}
    (hF : F'.cylinder.IsIdentification F.toMetricBundle e.map) (hA : F.IsConnection A) {a b : ℝ}
    (hab : ∀ s ∈ Ioo a b, 0 < e.sign * s) {C : ℝ≥0}
    (hC : ∀ s ∈ Ioo a b, F'.HasGap (fun y => toLp 2 fun j => A (e.map (s, y)) j.succ) C)
    (hq : ∀ s ∈ Ioo a b, ∀ y, F.IsSmoothAt q (e.map (s, y)) ∧ ‖q (e.map (s, y))‖ = 1) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ∫⁻ y, ‖q (e.map (t, y)) - 1‖ₑ ^ 4 ∂e.frame.volume ≤
      3 * (∫⁻ y, ‖q (e.map (s, y)) - 1‖ₑ ^ 4 ∂e.frame.volume + (1 + 4 * C ^ 2) *
        ∫⁻ r in Ioo a b, ∫⁻ y, ‖F.covForm A q (e.map (r, y))‖ₑ ^ 2 ∂e.frame.volume) := by
  simp only [← enorm_norm (F.covForm A q _)]
  set μ := e.frame.volume
  have hmem {r : ℝ} (hr : r ∈ Ioo a b) (y : e.Slice) : (r, y) ∈ e.map.source :=
    (e.mem_source_map _).2 (hab r hr)
  have hw {r : ℝ} (hr : r ∈ Ioo a b) (y : e.Slice) : F'.cylinder.IsSmoothAt (q ∘ e.map) (r, y) :=
    (hF.isSmoothAt_comp_iff (hmem hr y)).2 (hq r hr y).1
  set D : ℝ → e.Slice → ℝ := fun r y => ‖F.covForm A q (e.map (r, y))‖
  set P : ℝ → e.Slice → ℝ := fun r y => ‖q (e.map (r, y)) - star (q (e.map (r, y)))‖
  -- the gap of the slices
  have hgap {r : ℝ} (hr : r ∈ Ioo a b) :
      ∫⁻ y, ‖P r y‖ₑ ^ 2 ∂μ ≤ 4 * C ^ 2 * ∫⁻ y, ‖D r y‖ₑ ^ 2 ∂μ := by
    have hu : F'.IsSmooth fun y => q (e.map (r, y)) := MetricBundle.isSmooth_iff.2 fun y =>
      ContMDiffAt.comp (f := fun y => (r, y)) y (hw hr y) (contMDiffAt_const.prodMk contMDiffAt_id)
    have h1 := hC r hr (fun y => q (e.map (r, y)) - star (q (e.map (r, y))))
      ⟨hu.sub (isSmooth_star hu), HasCompactSupport.of_compactSpace _, fun y => by simp⟩
    have h2 : eLpNorm (F'.covForm (fun y => toLp 2 fun j => A (e.map (r, y)) j.succ)
        fun y => q (e.map (r, y)) - star (q (e.map (r, y)))) 2 μ ≤ 2 * eLpNorm (D r) 2 μ := by
      refine le_trans (eLpNorm_mono_real (g := fun y => 2 * D r y) fun y => ?_)
        ((eLpNorm_const_smul (2 : ℝ) (D r) 2 μ).le.trans_eq ?_)
      · refine (norm_covForm_sub_star_le (X := fun y => toLp 2 fun j => A (e.map (r, y)) j.succ)
          (fun i => hA.2 _ _) (hu.isDiffAt y)).trans
          (mul_le_mul_of_nonneg_left ?_ two_pos.le)
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          (le_add_of_nonneg_left (sq_nonneg _))
        rw [← covForm_slice hF (hmem hr y) (hq r hr y).1.isDiffAt, covForm_apply, Ring.lie_def,
          defect_apply, add_sub_assoc]
      · rw [Real.enorm_of_nonneg two_pos.le, ENNReal.ofReal_ofNat]
    have h3 := pow_le_pow_left' (h1.trans (mul_le_mul' le_rfl h2)) 2
    have h4 := PropertyP.eLpNorm_pow_eq_lintegral
      (fun y => q (e.map (r, y)) - star (q (e.map (r, y)))) μ 2
    have h5 := PropertyP.eLpNorm_pow_eq_lintegral (D r) μ 2
    rw [Nat.cast_ofNat] at h4 h5
    rw [mul_pow, mul_pow, h4, h5] at h3
    simp only [P, enorm_norm]
    refine h3.trans_eq ?_
    ring
  -- the derivative of the potential
  set f : ℝ → e.Slice → ℝ := fun r y =>
    (1 - (q (e.map (r, y))).re) ^ 2 * (2 + (q (e.map (r, y))).re) * (4 / 3)
  have hf (y : e.Slice) {r : ℝ} (hr : r ∈ Ioo a b) : ContDiffAt ℝ 1 (fun r => f r y) r ∧
      ‖_root_.deriv (fun r => f r y) r‖ₑ ≤ ‖P r y‖ₑ ^ 2 + ‖D r y‖ₑ ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_deriv_potential_le (contDiffAt_line (hw hr y)) (hq r hr y).2
    refine ⟨h1, ?_⟩
    have h3 : (_root_.deriv (fun t => (q ∘ e.map) (t, y)) r).re =
        (F.covForm A q (e.map (r, y)) 0).re := by
      have h4 : (A (e.map (r, y)) 0 * q (e.map (r, y))).re =
          (q (e.map (r, y)) * A (e.map (r, y)) 0).re := by
        simp only [Quaternion.re_mul]
        ring
      rw [← MetricBundle.cylinder_deriv_zero (hw hr y).isDiffAt, covForm_apply, Quaternion.re_add,
        Ring.lie_def, Quaternion.re_sub, h4, sub_self, add_zero]
      exact congrArg QuaternionAlgebra.re (hF.deriv_comp (hmem hr y) (hq r hr y).1.isDiffAt 0)
    have h4 : |_root_.deriv (fun r => f r y) r| ≤ P r y ^ 2 + D r y ^ 2 := by
      refine h2.trans (add_le_add le_rfl (sq_le_sq.2 ?_))
      rw [abs_of_nonneg (norm_nonneg (F.covForm A q (e.map (r, y))))]
      exact ((congrArg abs h3).trans_le (PropertyP.abs_re_le_norm _)).trans (PiLp.norm_apply_le _ 0)
    rw [← enorm_pow, ← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _),
      Real.enorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h4
  have hm {g : M → ℝ} (hg : ∀ r ∈ Ioo a b, ∀ y, ContinuousAt g (e.map (r, y))) : AEMeasurable
      (fun p : ℝ × e.Slice => ‖g (e.map p)‖ₑ ^ 2) ((volume.restrict (Ioo a b)).prod μ) := by
    have h2 : ContinuousOn (fun p => g (e.map p)) (Ioo a b ×ˢ univ) := fun p hp =>
      ((hg p.1 hp.1 p.2).comp (e.map.continuousAt (hmem hp.1 p.2))).continuousWithinAt
    have h3 := h2.aemeasurable (μ := volume.prod μ) (measurableSet_Ioo.prod .univ)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h3
    exact h3.enorm.pow_const 2
  have hP : AEMeasurable (fun p : ℝ × e.Slice => ‖P p.1 p.2‖ₑ ^ 2)
      ((volume.restrict (Ioo a b)).prod μ) := hm (g := fun x => ‖q x - star (q x)‖) fun r hr y => by
    have h2 := ((hq r hr y).1.add ((F.isParallel_star.isSmoothAt (hq r hr y).1).smul
      (contMDiffAt_const (c := -1)))).continuousAt_norm
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h2
    exact h2
  have hD : AEMeasurable (fun p : ℝ × e.Slice => ‖D p.1 p.2‖ₑ ^ 2)
      ((volume.restrict (Ioo a b)).prod μ) := hm (g := fun x => ‖F.covForm A q x‖) fun r hr y => by
    have h2 : (F.recentre hA.1).IsSmoothAt q (e.map (r, y)) := (hq r hr y).1
    have h3 := h2.gradient.continuousAt_norm
    rwa [gradient_recentre] at h3
  have hG : AEMeasurable (fun p : ℝ × e.Slice => ‖P p.1 p.2‖ₑ ^ 2 + ‖D p.1 p.2‖ₑ ^ 2)
      ((volume.restrict (Ioo a b)).prod μ) := hP.add hD
  have hf3 {r : ℝ} (hr : r ∈ Ioo a b) (y : e.Slice) :
      ‖q (e.map (r, y)) - 1‖ₑ ^ 4 ≤ 3 * ‖f r y‖ₑ ∧ ‖f r y‖ₑ ≤ ‖q (e.map (r, y)) - 1‖ₑ ^ 4 := by
    obtain ⟨h1, -, h2⟩ := norm_sub_one_pow (hq r hr y).2
    have h3 := abs_le.1 h2
    have h4 : f r y = ‖q (e.map (r, y)) - 1‖ ^ 4 * ((2 + (q (e.map (r, y))).re) / 3) := by
      rw [h1]
      ring
    have h5 : 0 ≤ f r y := by
      rw [h4]
      exact mul_nonneg (by positivity) (by linarith)
    have h6 : ‖q (e.map (r, y)) - 1‖ₑ ^ 4 = ENNReal.ofReal (‖q (e.map (r, y)) - 1‖ ^ 4) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [h6, Real.enorm_of_nonneg h5, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
    have h7 : 0 ≤ ‖q (e.map (r, y)) - 1‖ ^ 4 := by positivity
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · rw [h4]
      nlinarith
    · rw [h4]
      exact mul_le_of_le_one_right h7 (by linarith)
  calc ∫⁻ y, ‖q (e.map (t, y)) - 1‖ₑ ^ 4 ∂μ ≤ ∫⁻ y, 3 * ‖f t y‖ₑ ∂μ :=
        lintegral_mono fun y => (hf3 ht y).1
    _ = 3 * ∫⁻ y, ‖f t y‖ₑ ∂μ := lintegral_const_mul' _ _ (by simp)
    _ ≤ 3 * ∫⁻ y, (‖q (e.map (s, y)) - 1‖ₑ ^ 4 +
          ∫⁻ r in Ioo a b, (‖P r y‖ₑ ^ 2 + ‖D r y‖ₑ ^ 2)) ∂μ := by
        refine mul_le_mul' le_rfl (lintegral_mono fun y => ?_)
        have h1 := enorm_sub_le_setLIntegral (fun r hr => (hf y hr).1) hs ht
        have h2 := enorm_add_le (f s y) (f t y - f s y)
        rw [add_sub_cancel] at h2
        exact h2.trans (add_le_add (hf3 hs y).2 (h1.trans (setLIntegral_mono' measurableSet_Ioo
          fun r hr => (hf y hr).2)))
    _ = 3 * (∫⁻ y, ‖q (e.map (s, y)) - 1‖ₑ ^ 4 ∂μ +
          ∫⁻ r in Ioo a b, ∫⁻ y, (‖P r y‖ₑ ^ 2 + ‖D r y‖ₑ ^ 2) ∂μ) := by
        rw [lintegral_add_right' _ hG.lintegral_prod_left',
          ← lintegral_lintegral_swap (f := fun r y => ‖P r y‖ₑ ^ 2 + ‖D r y‖ₑ ^ 2) hG]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
        rw [← lintegral_prod _ hG]
        refine (lintegral_add_left' hP _).trans_le ?_
        rw [lintegral_prod _ hP, lintegral_prod _ hD, add_mul, one_mul, add_comm,
          ← lintegral_const_mul' _ _ (by finiteness)]
        exact add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioo fun r hr => hgap hr)

/-- **The drift of gauge transformations along an end.** -/
theorem lintegral_sub_pow_le {e : T.End J} {F' : QuaternionBundle e.frame}
    (hF : F'.cylinder.IsIdentification F.toMetricBundle e.map) (hA : F.IsConnection A) {a b : ℝ}
    (hab : ∀ s ∈ Ioo a b, 0 < e.sign * s) {C : ℝ≥0}
    (hC : ∀ s ∈ Ioo a b, F'.HasGap (fun y => toLp 2 fun j => A (e.map (s, y)) j.succ) C)
    {u v : M → ℍ[ℝ]} (hu : ∀ s ∈ Ioo a b, ∀ y,
      F.IsSmoothAt u (e.map (s, y)) ∧ ‖u (e.map (s, y))‖ = 1) (hv : v ∈ F.gaugeGroup) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ∫⁻ y, ‖u (e.map (t, y)) - v (e.map (t, y))‖ₑ ^ 4 ∂e.frame.volume ≤
      3 * (∫⁻ y, ‖u (e.map (s, y)) - v (e.map (s, y))‖ₑ ^ 4 ∂e.frame.volume + (1 + 4 * C ^ 2) *
        ∫⁻ r in Ioo a b, ∫⁻ y, ‖F.gaugeTransform u A (e.map (r, y)) -
          F.gaugeTransform v A (e.map (r, y))‖ₑ ^ 2 ∂e.frame.volume) := by
  have h0 := ne_zero_of_mem_gaugeGroup hv
  have h1 (x : M) : ‖u x * (v x)⁻¹ - 1‖ₑ = ‖u x - v x‖ₑ := enorm_eq_iff_norm_eq.2 (by
    rw [← mul_inv_cancel₀ (h0 x), ← sub_mul, norm_mul, norm_inv, hv.2, inv_one, mul_one])
  have h2 := lintegral_sub_one_pow_le hF hA hab hC (q := fun x => u x * (v x)⁻¹) (fun s hs y =>
    ⟨isSmoothAt_mul (hu s hs y).1 (isSmoothAt_inv (hv.1.isSmoothAt _) (h0 _)), by
      rw [norm_mul, norm_inv, (hu s hs y).2, hv.2, inv_one, mul_one]⟩) hs ht
  simp only [h1] at h2
  refine h2.trans (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
    (setLIntegral_mono' measurableSet_Ioo fun r hr => lintegral_mono fun y => le_of_eq ?_))))
  refine congrArg (· ^ 2) (enorm_eq_iff_norm_eq.2 ?_)
  rw [← norm_defect_mul_inv (hu r hr y).1 (hu r hr y).2 (hv.1.isSmoothAt _) (hv.2 _)]
  refine congrArg norm (PiLp.ext fun i => ?_)
  rw [covForm_apply, Ring.lie_def, defect_apply, add_sub_assoc]

end FurtherProofs.InstantonKnot.QuaternionBundle
