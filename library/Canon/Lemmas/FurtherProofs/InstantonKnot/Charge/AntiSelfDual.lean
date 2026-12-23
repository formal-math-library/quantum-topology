/-
One-forms whose exterior derivative is anti-self-dual.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet

/-!
# Forms with anti-self-dual exterior derivative

Let `F` be a bundle without curvature over a closed four-manifold.  If the exterior derivative of a
one-form with values in `F` is anti-self-dual, then it vanishes, since the charge of the multiples
of the form is zero.  So the kernel of the deformation operator consists of harmonic forms.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.extDeriv_eq_zero_of_selfDual`: such a form is
  closed.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isJet_of_mem_ker`: the kernel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The curvature of the multiples of a form in a flat bundle. -/
private theorem curvature_const_smul (h0 : ∀ i j x, F.curvatureMap i j x = 0)
    (ha : F.IsConnection a) (t : ℝ) (i j : Fin 4) (x : M) :
    F.curvature (t • a) i j x = t • F.extDeriv a i j x + t ^ 2 • ⁅a x i, a x j⁆ := by
  have h1 : F.curvature 0 i j x = 0 := eq_zero_of_forall_lie
    (re_curvature (fun _ _ => rfl) (MetricBundle.isSmooth_zero.isDiffAt _) _ _) fun v => by
      rw [← curvatureMap_apply, h0]
      rfl
  have h2 := ha.1.isDiffAt x
  have h3 (i : Fin 4) : F.forms.deriv i (t • a) x = t • F.forms.deriv i a x :=
    MetricBundle.deriv_const_smul h2 t
  rw [curvature_eq ((ha.const_smul t).1.isDiffAt x), h1, zero_add, MetricBundle.extDeriv, h3, h3]
  simp only [MetricBundle.extDeriv, PiLp.smul_apply, Pi.smul_apply, Ring.lie_def,
    smul_mul_smul_comm]
  module

variable [CompactSpace M] [T2Space M]

/-- **Forms with anti-self-dual exterior derivative are closed**, if the bundle is flat. -/
theorem extDeriv_eq_zero_of_selfDual (h0 : ∀ i j x, F.curvatureMap i j x = 0)
    (ha : F.IsConnection a)
    (h : ∀ i x, PropertyP.selfDual (fun j k => F.extDeriv a j k x) i = 0) (i j : Fin 4) (x : M) :
    F.extDeriv a i j x = 0 := by
  borelize E M
  have hd (i : Fin 3) (x : M) :
      F.extDeriv a (i + 1).succ (i + 2).succ x = -F.extDeriv a 0 i.succ x :=
    (neg_eq_of_add_eq_zero_right (h i x)).symm
  have hc (t : ℝ) (x : M) : F.chargeDensity (t • a) x = t ^ 2 * ∑ i : Fin 3,
      ‖F.extDeriv a 0 i.succ x‖ ^ 2 + t ^ 3 * ∑ i : Fin 3,
        ⟪F.extDeriv a 0 i.succ x, ⁅a x 0, a x i.succ⁆ - ⁅a x (i + 1).succ, a x (i + 2).succ⁆⟫ -
          t ^ 4 * ∑ i : Fin 3, ⟪⁅a x 0, a x i.succ⁆, ⁅a x (i + 1).succ, a x (i + 2).succ⁆⟫ := by
    simp only [chargeDensity, curvature_const_smul h0 ha, hd, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_neg_right, real_inner_self_eq_norm_sq, conj_trivial,
      real_inner_comm (F.extDeriv a 0 i.succ x) ⁅a x 0, a x i.succ⁆]
    ring
  -- the charge vanishes for all multiples of the form
  have hi (t : ℝ) : Integrable (F.chargeDensity (t • a)) T.volume ∧
      ∫ x, F.chargeDensity (t • a) x ∂T.volume = 0 := by
    have h1 := integral_chargeDensity_sub_eq_zero (ha.const_smul 0) (ha.const_smul t)
      (.of_compactSpace _)
    have h2 : F.chargeDensity ((0 : ℝ) • a) = 0 := funext fun x => (hc 0 x).trans (by simp)
    simpa only [h2, Pi.zero_apply, sub_zero] using h1
  have hq : (fun x => ∑ i : Fin 3, ‖F.extDeriv a 0 i.succ x‖ ^ 2) = 0 := by
    have h1 : (fun x => ∑ i : Fin 3, ‖F.extDeriv a 0 i.succ x‖ ^ 2) = fun x =>
        (24⁻¹ : ℝ) * (16 * (F.chargeDensity ((1 : ℝ) • a) x + F.chargeDensity ((-1 : ℝ) • a) x) -
          (F.chargeDensity ((2 : ℝ) • a) x + F.chargeDensity ((-2 : ℝ) • a) x)) := by
      funext x
      simp only [hc]
      ring
    have hcont (t : ℝ) := continuous_chargeDensity (ha.const_smul t)
    have hadd (t : ℝ) : Integrable (fun x => F.chargeDensity (t • a) x +
        F.chargeDensity (-t • a) x) T.volume := (hi t).1.add (hi (-t)).1
    refine (Continuous.ae_eq_iff_eq T.volume ?_ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun i _ => by positivity) ?_).1
        ?_)
    · rw [h1]
      exact continuous_const.mul ((continuous_const.mul ((hcont _).add (hcont _))).sub
        ((hcont _).add (hcont _)))
    · rw [h1]
      exact (((hadd 1).const_mul 16).sub (hadd 2)).const_mul _
    · rw [h1, integral_const_mul, integral_sub ((hadd 1).const_mul 16) (hadd 2), integral_const_mul,
        integral_add (hi _).1 (hi _).1, integral_add (hi _).1 (hi _).1]
      simp only [(hi _).2, add_zero, mul_zero, sub_zero]
  have h1 (i : Fin 3) : F.extDeriv a 0 i.succ x = 0 := by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 (congrFun hq x) i
      (Finset.mem_univ i)
    simpa using h2
  have h2 (i : Fin 3) : F.extDeriv a (i + 1).succ (i + 2).succ x = 0 := by rw [hd, h1, neg_zero]
  have h3 {i j : Fin 4} (h : F.extDeriv a i j x = 0) : F.extDeriv a j i x = 0 := by
    rw [← neg_eq_zero, ← h]
    exact neg_sub _ _
  refine Fin.cases (Fin.cases (sub_self _) h1 j) (fun i => Fin.cases (h3 (h1 i)) (fun j => ?_) j) i
  fin_cases i <;> fin_cases j
  exacts [sub_self _, h2 2, h3 (h2 1), h3 (h2 2), sub_self _, h2 0, h2 1, h3 (h2 0), sub_self _]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The kernel of the deformation operator** of a flat bundle consists of closed forms without
divergence. -/
theorem exists_isJet_of_mem_ker (hE : Module.finrank ℝ E = 4)
    (h0 : ∀ i j x, F.curvatureMap i j x = 0) {J : F.imaginaryForms.jets}
    (hJ : J ∈ (F.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.ker) :
    ∃ w, F.imaginaryForms.IsJet J.1 w ∧ (∀ x, F.divergence (fun y => toForm (w y)) x = 0) ∧
      ∀ i j x, F.extDeriv (fun y => toForm (w y)) i j x = 0 := by
  obtain ⟨w, hw, hw0⟩ := F.isParallelSymbol_imaginarySymbol.exists_isJet
    isDiracSymbol_imaginarySymbol hE (κ := 0) (J := J) MetricBundle.isSmooth_zero (by
      rw [show F.imaginaryForms.diracOperator imaginarySymbol 0 J = 0 from hJ]
      exact Lp.coeFn_zero _ _ _)
  have h1 (x : M) : ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i (fun y => toForm (w y)) x) = 0 := by
    have h2 := congrArg toForm (hw0 x)
    rw [map_sum, Pi.zero_apply, map_zero] at h2
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [toForm_imaginarySymbol]
    exact congrArg _ (isParallel_toForm.deriv (hw.isSmooth.isDiffAt x) i)
  refine ⟨w, hw, fun x => ?_, fun i j x => extDeriv_eq_zero_of_selfDual h0
    (isConnection_toForm hw.isSmooth) (fun i x => ?_) i j x⟩
  · rw [← MetricBundle.sum_valueSymbol_deriv_zero, h1, PiLp.zero_apply]
  · refine (MetricBundle.sum_valueSymbol_deriv_succ F.toMetricBundle _ x i).symm.trans ?_
    rw [h1, PiLp.zero_apply]

end FurtherProofs.InstantonKnot.QuaternionBundle
