/-
The energy identity of solutions on a cylinder with a hole.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume

/-!
# The energy identity off a hole

Let `A` be a connection on the cylinder over a closed three-manifold which solves the equation of
anti-self-duality with the slice term `S` off a set `Z`, the hole.  If the gradient of `S` vanishes
on `Z`, then the energy identity holds off `Z`.  For other connections there is an error.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.setIntegral_sum_sq_add`: the identity.
* `FurtherProofs.InstantonKnot.SliceTerm.setIntegral_sum_sq_add_le`: the inequality with an error.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
  {A : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {a b : ℝ}

omit [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
/-- The error of the equation is a smooth path of one-forms. -/
theorem isSmooth_error (hA : F.cylinder.IsConnection A) :
    F.forms.cylinder.IsSmooth fun p => WithLp.toLp 2 fun i =>
      F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i := by
  have h : F.cylinder.forms.IsSmooth (selfDualForm (F.cylinder.selfDualCurvature A)) :=
    F.toMetricBundle.cylinder_values ▸ F.cylinder.isSmooth_selfDualCurvature hA.1
  exact (MetricBundle.isSmooth_forms_cylinder_iff.1 h).2.add
    (S.isConnectionPath hA.isConnectionPath_timeSlice).isSmooth

omit [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
/-- The square of the error is continuous. -/
theorem continuous_sum_sq_error (hA : F.cylinder.IsConnection A) : Continuous fun p =>
    ∑ i : Fin 3, ‖F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i‖ ^ 2 :=
  ((S.isSmooth_error hA).continuous_norm.pow 2).congr fun p => by
    rw [Pi.pow_apply, PiLp.norm_sq_eq_of_L2]

variable {Z : Set (ℝ × N)}

/-- The charge off a hole in a piece of the cylinder. -/
private theorem setIntegral_chargeDensity_eq (hA : F.cylinder.IsConnection A) (hab : a ≤ b)
    (hS : ∀ t ∈ Icc a b, ∀ y, (t, y) ∈ Z → S.toFun (timeSlice A t) y = 0) :
    ∫ p in Icc a b ×ˢ univ \ Z, (∑ i : Fin 3, (‖F.cylinder.curvature A 0 i.succ p‖ ^ 2 -
        ⟪F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i,
          F.cylinder.curvature A 0 i.succ p⟫)) ∂T.cylinder.volume +
        (S.function (timeSlice A b) - S.function (timeSlice A a)) =
      ∫ p in Icc a b ×ˢ univ \ Z, F.cylinder.chargeDensity A p ∂T.cylinder.volume := by
  have hp := hA.isConnectionPath_timeSlice
  set g : ℝ × N → ℝ := fun p => ∑ i : Fin 3,
    ⟪S.toFun (timeSlice A p.1) p.2 i, F.cylinder.curvature A 0 i.succ p⟫
  have hg : Continuous g := ((S.isConnectionPath hp).isSmooth.contMDiff_inner
    hA.isSmooth_curvature_cylinder_zero).continuous
  have hi {f : ℝ × N → ℝ} (hf : Continuous f) :
      IntegrableOn f (Icc a b ×ˢ univ) T.cylinder.volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have h1 : S.function (timeSlice A b) - S.function (timeSlice A a) =
      ∫ p in Icc a b ×ˢ univ, g p ∂T.cylinder.volume := by
    have h2 : Continuous fun t => ∫ y, g (t, y) ∂T.volume := by
      simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
        (f := fun t y => g (t, y)) hg isCompact_univ
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => S.hasDerivAt_function_timeSlice hA t) (h2.intervalIntegrable a b),
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, T.volume_cylinder,
      setIntegral_prod _ (by simpa only [T.volume_cylinder] using hi hg)]
    simp only [Measure.restrict_univ]
    rfl
  have h2 : ∫ p in Icc a b ×ˢ univ, g p ∂T.cylinder.volume =
      ∫ p in Icc a b ×ˢ univ \ Z, g p ∂T.cylinder.volume := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Icc.prod .univ)
      sdiff_subset fun p hp => ?_
    have h3 : p ∈ Z := not_not.1 fun h => hp.2 ⟨hp.1, h⟩
    exact Finset.sum_eq_zero fun i _ => by
      rw [hS p.1 hp.1.1 p.2 h3, PiLp.zero_apply, inner_zero_left]
  have h3 := (hi (QuaternionBundle.continuous_chargeDensity hA)).mono_set (sdiff_subset (t := Z))
  have h4 := (hi hg).mono_set (sdiff_subset (t := Z))
  rw [h1, h2, ← eq_sub_iff_add_eq, ← integral_sub h3 h4]
  refine integral_congr_ae (.of_forall fun p => ?_)
  beta_reduce
  rw [QuaternionBundle.chargeDensity, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h5 : F.cylinder.selfDualCurvature A i p = F.cylinder.curvature A 0 i.succ p +
      F.cylinder.curvature A (i + 1).succ (i + 2).succ p := rfl
  rw [h5, ← real_inner_self_eq_norm_sq, ← inner_sub_left, real_inner_comm, ← inner_neg_right,
    real_inner_comm (F.cylinder.curvature A 0 i.succ p) (S.toFun _ _ i), ← inner_sub_right]
  congr 1
  abel

/-- **The energy identity off a hole** in a piece of the cylinder. -/
theorem setIntegral_sum_sq_add (hA : F.cylinder.IsConnection A) (hab : a ≤ b)
    (hZ : MeasurableSet Z)
    (hS : ∀ t ∈ Icc a b, ∀ y, (t, y) ∈ Z → S.toFun (timeSlice A t) y = 0)
    (h : ∀ t ∈ Icc a b, ∀ y, (t, y) ∉ Z → ∀ i,
      F.cylinder.selfDualCurvature A i (t, y) + S.toFun (timeSlice A t) y i = 0) :
    (∫ p in Icc a b ×ˢ univ \ Z, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2
        ∂T.cylinder.volume) + (S.function (timeSlice A b) - S.function (timeSlice A a)) =
      ∫ p in Icc a b ×ˢ univ \ Z, F.cylinder.chargeDensity A p ∂T.cylinder.volume := by
  rw [← S.setIntegral_chargeDensity_eq hA hab hS]
  congr 1
  refine setIntegral_congr_fun ((measurableSet_Icc.prod .univ).diff hZ) fun p hp =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [h p.1 hp.1.1 p.2 hp.2 i, inner_zero_left, sub_zero]

/-- **The energy inequality off a hole** in a piece of the cylinder, for connections which need not
solve the equation. -/
theorem setIntegral_sum_sq_add_le (hA : F.cylinder.IsConnection A) (hab : a ≤ b)
    (hS : ∀ t ∈ Icc a b, ∀ y, (t, y) ∈ Z → S.toFun (timeSlice A t) y = 0) :
    (∫ p in Icc a b ×ˢ univ \ Z, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2
        ∂T.cylinder.volume) / 2 + (S.function (timeSlice A b) - S.function (timeSlice A a)) ≤
      (∫ p in Icc a b ×ˢ univ \ Z, F.cylinder.chargeDensity A p ∂T.cylinder.volume) +
        (∫ p in Icc a b ×ˢ univ \ Z, ∑ i : Fin 3,
          ‖F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i‖ ^ 2
            ∂T.cylinder.volume) / 2 := by
  have hi {f : ℝ × N → ℝ} (hf : Continuous f) :
      IntegrableOn f (Icc a b ×ˢ univ \ Z) T.cylinder.volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set sdiff_subset
  have h1 := hA.continuous_sum_sq_curvature_zero
  have h2 := S.continuous_sum_sq_error hA
  have h3 : Continuous fun p => ∑ i : Fin 3, (‖F.cylinder.curvature A 0 i.succ p‖ ^ 2 -
      ⟪F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i,
        F.cylinder.curvature A 0 i.succ p⟫) := by
    simp only [Finset.sum_sub_distrib]
    exact h1.sub ((S.isSmooth_error hA).contMDiff_inner
      hA.isSmooth_curvature_cylinder_zero).continuous
  rw [← S.setIntegral_chargeDensity_eq hA hab hS, add_right_comm, add_le_add_iff_right,
    ← integral_div, ← integral_div, ← integral_add (hi h3) ((hi h2).div_const 2)]
  refine integral_mono ((hi h1).div_const 2) ((hi h3).add ((hi h2).div_const 2)) fun p => ?_
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h4 := real_inner_le_norm
    (F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i)
    (F.cylinder.curvature A 0 i.succ p)
  have h5 := two_mul_le_add_sq
    ‖F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i‖
    ‖F.cylinder.curvature A 0 i.succ p‖
  linarith

end FurtherProofs.InstantonKnot.SliceTerm
