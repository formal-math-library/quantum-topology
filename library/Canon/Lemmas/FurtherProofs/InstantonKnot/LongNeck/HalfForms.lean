/-
Sections over a manifold with a long neck, carried to its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms

/-!
# Sections over the halves of a long neck

A section over a manifold with a long neck, cut off behind the middle of the neck, is a section over
the manifold with an infinite end of which a half is a part.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckHalf.isConnection_toHalf`: connections.
* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckHalf.orderSize_toHalf`: the sizes of derivatives
  agree before the cut-off.
* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckHalf.orderSize_one_toHalf_le`: first derivatives.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

open PropertyP (halfCut contDiff_halfCut halfCut_eq_zero abs_halfCut_le toHalf toHalf_eq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {n : ℕ} {T' : MetricFrame I' L n} {j : OpenPartialHomeomorph L M} {s : L → ℝ}
  {σ : M → ℝ} {r : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : M → V} {x : L}

namespace IsNeckTime

variable (hs : T'.IsNeckTime s)
include hs

omit [ChartedSpace H M] in
/-- Before the cut-off a function is not changed. -/
theorem toHalf_eventuallyEq (hx : s x < r + 1) : toHalf j s r f =ᶠ[𝓝 x] f ∘ j := by
  filter_upwards [(isOpen_lt hs.contMDiff.continuous continuous_const).mem_nhds hx] with z hz
  exact toHalf_eq (le_of_lt hz)

omit [ChartedSpace H M] in
/-- Nothing is left behind the cut-off. -/
theorem toHalf_eventuallyEq_zero (hx : r + 3 / 2 < s x) : toHalf j s r f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isOpen_lt continuous_const hs.contMDiff.continuous).mem_nhds hx] with z hz
  have hz' : r + 3 / 2 < s z := hz
  rw [toHalf, halfCut_eq_zero (by linarith), zero_smul, Pi.zero_apply]

theorem contMDiff_halfCut : ContMDiff I' 𝓘(ℝ) ∞ fun x => halfCut (s x - r) :=
  contDiff_halfCut.comp_contMDiff (hs.contMDiff.sub contMDiff_const)

/-- The derivative of the cut-off. -/
theorem norm_tensorDeriv_halfCut_le {D : ℝ≥0} (hD : ∀ t, |deriv halfCut t| ≤ D) (p : V) :
    ‖T'.tensorDeriv V (fun x => halfCut (s x - r)) x p‖ ≤ D * ‖p‖ := by
  have h1 (i : Fin n) : frameDeriv T'.frame i (fun x => halfCut (s x - r)) x =
      deriv halfCut (s x - r) * frameDeriv T'.frame i s x := by
    rw [PropertyP.frameDeriv_comp_real (p := fun t => halfCut (t - r))
      ((contDiff_halfCut.differentiable (by simp)).comp
        (differentiable_id.sub_const r) |>.differentiableAt)
      (hs.contMDiff.mdifferentiableAt (by simp)), deriv_comp_sub_const]
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg D.2 (norm_nonneg p)) |>.2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  simp only [tensorDeriv_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, h1,
    ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (sq_nonneg _)
    (hs.sum_sq_frameDeriv_le x)).trans ?_) (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hD _) 2

end IsNeckTime

namespace IsNeckHalf

variable [IsManifold I ∞ M] {T : MetricFrame I M n} (h : T'.IsNeckHalf T j s σ r)
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
include h

/-- **Smooth sections are carried to smooth sections.** -/
theorem isSmooth_toHalf (hF : F'.IsIdentification F j) (hs : T'.IsNeckTime s) (hr : 2 ≤ r)
    (hf : F.IsSmooth f) : F'.IsSmooth (toHalf j s r f) := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  rcases lt_or_ge (s x) (2 * r) with hx | hx
  · exact .smul hs.contMDiff_halfCut.contMDiffAt
      ((hF.isSmoothAt_comp_iff (h.source_eq ▸ hx)).2 (hf.isSmoothAt _))
  · exact (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq
      (hs.toHalf_eventuallyEq_zero (by linarith))

variable [CompleteSpace E] [CompleteSpace E']

/-- **Connections are carried to connections.** -/
theorem isConnection_toHalf {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    (hF : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hs : T'.IsNeckTime s) (hr : 2 ≤ r)
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    F'.IsConnection (toHalf j s r A) := by
  refine ⟨h.isSmooth_toHalf hF.forms hs hr hA.1, fun x i => ?_⟩
  show (halfCut (s x - r) • A (j x) i).re = 0
  rw [Quaternion.re_smul, hA.2, smul_zero]

/-- **The sizes of derivatives agree** before the cut-off. -/
theorem orderSize_toHalf (hF : F'.IsIdentification F j) (hs : T'.IsNeckTime s) (hr : 1 ≤ r) (m : ℕ)
    (hf : F.IsSmooth f) (hx : s x < r + 1) :
    F'.orderSize m (toHalf j s r f) x = F.orderSize m f (j x) := by
  have hxj : x ∈ j.source := by
    rw [h.source_eq]
    show s x < 2 * r
    linarith
  rw [MetricBundle.orderSize_congr_of_eventuallyEq m (hs.toHalf_eventuallyEq hx),
    hF.orderSize_comp m hxj (hf.isSmoothAt _)]

/-- **First derivatives of sections which are carried to a half.** -/
theorem orderSize_one_toHalf_le (hF : F'.IsIdentification F j) (hs : T'.IsNeckTime s) (hr : 2 ≤ r)
    {D : ℝ≥0} (hD : ∀ t, |deriv halfCut t| ≤ D) (hf : F.IsSmooth f) (x : L) :
    F'.orderSize 1 (toHalf j s r f) x ≤
      ((1 + D : ℝ≥0) : ℝ≥0∞) * j.source.indicator (F.orderSize 1 f ∘ j) x := by
  rcases lt_or_ge (s x) (2 * r) with hx | hx
  · have hxj : x ∈ j.source := by rwa [h.source_eq]
    have hc : ‖halfCut (s x - r)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact abs_halfCut_le _
    have hd : ‖T'.tensorDeriv V (fun x => halfCut (s x - r)) x (f (j x))‖ₑ ≤ D * ‖f (j x)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul D.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hs.norm_tensorDeriv_halfCut_le hD _)
    have h1 : F'.gradient (toHalf j s r f) x = halfCut (s x - r) • F.gradient f (j x) +
        T'.tensorDeriv V (fun x => halfCut (s x - r)) x (f (j x)) := by
      rw [← hF.gradient_comp hxj (hf.isDiffAt _)]
      exact MetricBundle.gradient_smul (hs.contMDiff_halfCut.mdifferentiableAt (by simp))
        ((hF.isDiffAt_comp_iff hxj).2 (hf.isDiffAt _))
    rw [indicator_of_mem hxj, Function.comp_apply, MetricBundle.orderSize_succ,
      MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, MetricBundle.orderSize_zero, h1,
      toHalf, enorm_smul]
    calc _ ≤ ‖f (j x)‖ₑ + (‖F.gradient f (j x)‖ₑ + D * ‖f (j x)‖ₑ) := by
          refine add_le_add (mul_le_of_le_one_left' hc) ((enorm_add_le _ _).trans ?_)
          rw [enorm_smul]
          exact add_le_add (mul_le_of_le_one_left' hc) hd
      _ ≤ _ := by
        rw [← add_assoc, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
        exact add_le_add le_rfl (mul_le_mul_right le_self_add _)
  · have h1 := hs.toHalf_eventuallyEq_zero (j := j) (f := f) (r := r) (x := x) (by linarith)
    rw [MetricBundle.orderSize_congr_of_eventuallyEq 1 h1,
      MetricBundle.orderSize_eq_zero_of_notMem_tsupport 1 (by simp)]
    exact zero_le

end IsNeckHalf

end FurtherProofs.InstantonKnot.MetricFrame
