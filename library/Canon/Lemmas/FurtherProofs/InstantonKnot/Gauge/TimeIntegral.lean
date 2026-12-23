/-
The growth of covariant derivatives along the line of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Covariant derivatives along the line of a cylinder

On a cylinder the derivative in the direction of the line commutes with the covariant derivatives.
So the change of the covariant derivatives of a section, up to an order, between two times is
bounded by the integral of those of its derivative in the direction of the line.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.orderSize_sub_cylinder_le`: the change.
* `FurtherProofs.InstantonKnot.MetricBundle.orderSize_cylinder_le`: the growth of the norm.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : ℝ × N → V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Translated sections are smooth. -/
theorem IsSmooth.comp_add (hf : F.cylinder.IsSmooth f) (c : ℝ) :
    F.cylinder.IsSmooth fun p => f (p.1 + c, p.2) := fun k => (hf k).comp
  ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn fun _ hp => hp

/-- The derivatives of translated sections. -/
theorem orderSize_comp_add (hf : F.cylinder.IsSmooth f) (m : ℕ) (c : ℝ) (p : ℝ × N) :
    F.cylinder.orderSize m (fun p => f (p.1 + c, p.2)) p =
      F.cylinder.orderSize m f (p.1 + c, p.2) :=
  (F.isIdentification_translate c).orderSize_comp m (mem_univ p) (hf.isSmoothAt _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The change of a section in a time. -/
private theorem enorm_sub_cylinder_le (hf : F.cylinder.IsSmooth f) (s t : ℝ) (x : N) :
    ‖f (t, x) - f (s, x)‖ₑ ≤ ∫⁻ r in uIoc s t, ‖F.cylinder.deriv 0 f (r, x)‖ₑ := by
  wlog hst : s ≤ t generalizing s t
  · rw [uIoc_comm, enorm_sub_rev]
    exact this t s (not_le.1 hst).le
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ fun r => F.cylinder.read (T.index x) f (r, x) :=
    (hf (T.index x)).comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun r =>
      T.mem_source_index x
  have h2 : ContDiff ℝ ∞ fun r => f (r, x) := by
    convert (F.turn (T.index x) x).symm.contDiff.comp h1.contDiff using 1
    exact funext fun r => ((F.turn (T.index x) x).symm_apply_apply (f (r, x))).symm
  have h3 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (h2.of_le (by simp)).contDiffOn hst
  simp only [(hasDerivAt_cylinder (hf.isDiffAt (_, x))).deriv] at h3
  rwa [uIoc_of_le hst, restrict_Ioc_eq_restrict_Icc]

variable [BoundarylessManifold I N]

/-- The derivative in the direction of the line commutes with the gradient. -/
private theorem forms_cylinder_deriv_zero (hf : F.cylinder.IsSmooth f) (p : ℝ × N) :
    F.cylinder.forms.deriv 0 (F.cylinder.gradient f) p =
      F.cylinder.gradient (F.cylinder.deriv 0 f) p := PiLp.ext fun j => by
  have h1 := (isSmooth_gradient hf).isDiffAt p
  refine Eq.trans ?_ (deriv_forms_cylinder_left h1 j)
  refine Fin.cases rfl (fun j => sub_eq_zero.1 ?_) j
  refine (extDeriv_gradient (hf.isSmoothAt p) 0 j.succ).trans ?_
  rw [F.curvatureMap_cylinder_zero, zero_apply]

/-- Covariant derivatives of one-forms as paths of pairs. -/
private theorem orderSize_consForm_symm (F : MetricBundle T V) (m : ℕ)
    {a : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => V} (ha : F.cylinder.forms.IsSmooth a) (p : ℝ × N) :
    (F.prod F.forms).cylinder.orderSize m (fun q => (consForm n V).symm (a q)) p =
      F.cylinder.forms.orderSize m a p := by
  refine le_antisymm (F.isParallel_consForm.symm.orderSize_le
    (fun v => ((consForm n V).symm.norm_map v).le) m ha p) ?_
  simpa using F.isParallel_consForm.orderSize_le (fun v => ((consForm n V).norm_map v).le) m
    (F.isParallel_consForm.symm.isSmooth ha) p

/-- **The change along the line**, with the derivative of the cylinder. -/
private theorem orderSize_sub_cylinder_le_deriv (F : MetricBundle T V) (m : ℕ) {f : ℝ × N → V}
    (hf : F.cylinder.IsSmooth f) (c t : ℝ) (x : N) :
    F.cylinder.orderSize m (fun p => f (p.1 + c, p.2) - f p) (t, x) ≤
      ∫⁻ r in uIoc t (t + c), F.cylinder.orderSize m (F.cylinder.deriv 0 f) (r, x) := by
  induction m generalizing V with
  | zero => exact enorm_sub_cylinder_le hf t (t + c) x
  | succ m ih =>
    have hg := isSmooth_gradient hf
    have hc := hf.comp_add c
    have h1 := ih (F.prod F.forms) (f := fun q => (consForm n V).symm (F.cylinder.gradient f q))
      (F.isParallel_consForm.symm.isSmooth hg)
    have h2 : (F.prod F.forms).cylinder.deriv 0 (fun q => (consForm n V).symm
        (F.cylinder.gradient f q)) = fun q => (consForm n V).symm
          (F.cylinder.gradient (F.cylinder.deriv 0 f) q) := funext fun q =>
      (F.isParallel_consForm.symm.deriv (hg.isDiffAt q) 0).trans
        (congrArg (consForm n V).symm (forms_cylinder_deriv_zero hf q))
    have h3 : (fun q : ℝ × N => (consForm n V).symm (F.cylinder.gradient f (q.1 + c, q.2)) -
        (consForm n V).symm (F.cylinder.gradient f q)) = fun q => (consForm n V).symm
          (F.cylinder.gradient (fun p => f (p.1 + c, p.2) - f p) q) := funext fun q => by
      rw [← map_sub]
      refine congrArg (consForm n V).symm (PiLp.ext fun i => ?_)
      exact (congrArg (· - _) ((F.isIdentification_translate c).deriv_comp (mem_univ q)
        (hf.isDiffAt _) i).symm).trans (deriv_sub (hc.isDiffAt q) (hf.isDiffAt q)).symm
    simp only [h2, h3, F.orderSize_consForm_symm m (isSmooth_gradient (hc.sub hf)),
      F.orderSize_consForm_symm m (isSmooth_gradient hf.cylinder_deriv_zero)] at h1
    simp only [orderSize_succ]
    exact (add_le_add (enorm_sub_cylinder_le hf t (t + c) x) h1).trans (le_lintegral_add _ _)

/-- **The change along the line** of the covariant derivatives of a section of a cylinder. -/
theorem orderSize_sub_cylinder_le (F : MetricBundle T V) (m : ℕ) {f : ℝ × N → V}
    (hf : F.cylinder.IsSmooth f) (c t : ℝ) (x : N) :
    F.cylinder.orderSize m (fun p => f (p.1 + c, p.2) - f p) (t, x) ≤
      ∫⁻ r in uIoc t (t + c),
        F.cylinder.orderSize m (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (r, x) := by
  convert F.orderSize_sub_cylinder_le_deriv m hf c t x using 4 with r
  exact funext fun p => (cylinder_deriv_zero (hf.isDiffAt p)).symm

/-- **Growth along the line** of the covariant derivatives of a section of a cylinder. -/
theorem orderSize_cylinder_le (F : MetricBundle T V) (m : ℕ) {f : ℝ × N → V}
    (hf : F.cylinder.IsSmooth f) (s t : ℝ) (x : N) :
    F.cylinder.orderSize m f (t, x) ≤ F.cylinder.orderSize m f (s, x) +
      ∫⁻ r in uIoc s t,
        F.cylinder.orderSize m (fun p => _root_.deriv (fun r => f (r, p.2)) p.1) (r, x) := by
  have h1 := F.orderSize_sub_cylinder_le m hf (t - s) s x
  have h2 := orderSize_add_le m hf ((hf.comp_add (t - s)).sub hf) (s, x)
  simp only [add_sub_cancel, orderSize_comp_add hf] at h1 h2
  exact h2.trans (add_le_add le_rfl h1)

end FurtherProofs.InstantonKnot.MetricBundle
