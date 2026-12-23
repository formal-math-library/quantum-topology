/-
The energy identity of solutions on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceGradient
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath

/-!
# The energy identity on a cylinder

Let `A` be a connection on the cylinder over a closed three-manifold which solves the equation of
anti-self-duality with the slice term `S`.  Then the charge of a piece of the cylinder is the square
of the curvature in the direction of the time and the difference of the function of `S` at both
ends.

## Main definition

* `FurtherProofs.InstantonKnot.timeSlice`: the connections on the slices.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.hasDerivAt_function_timeSlice`: the derivative of the
  function of `S` along the slices.
* `FurtherProofs.InstantonKnot.SliceTerm.integral_sum_sq_add`: the energy identity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The restriction of a one-form on the cylinder to the slice of the time `t`. -/
def timeSlice {N : Type*} {n : ℕ} (A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (t : ℝ)
    (y : N) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => A (t, y) i.succ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

namespace QuaternionBundle.IsConnection

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {A : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hA : F.cylinder.IsConnection A)
include hA

/-- The slices of a connection are a smooth path. -/
theorem isConnectionPath_timeSlice : F.IsConnectionPath (timeSlice A) :=
  ⟨(MetricBundle.isSmooth_forms_cylinder_iff.1 hA.1).2, fun _ _ _ => hA.2 _ _⟩

/-- The component of a connection in the direction of the time. -/
theorem isSmooth_apply_zero : F.cylinder.IsSmooth fun p => A p 0 :=
  (MetricBundle.isSmooth_forms_cylinder_iff.1 hA.1).1

/-- The curvature in the direction of the time is the velocity of the slices, less a gauge
direction. -/
theorem curvature_cylinder_zero_eq (p : ℝ × N) (i : Fin n) : F.cylinder.curvature A 0 i.succ p =
    (_root_.deriv (fun t => timeSlice A t p.2) p.1 -
      F.covForm (timeSlice A p.1) (fun y => A (p.1, y) 0) p.2) i := by
  have h1 := MetricBundle.hasDerivAt_cylinder (hA.isConnectionPath_timeSlice.isSmooth.isDiffAt p)
  have h2 : HasDerivAt (fun t => A (t, p.2) i.succ)
      (_root_.deriv (fun t => timeSlice A t p.2) p.1 i) p.1 := by
    rw [h1.deriv]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt p.1 h1
  rw [QuaternionBundle.curvature_cylinder_zero (hA.1.isDiffAt p), h2.deriv, PiLp.sub_apply,
    QuaternionBundle.covForm_apply, sub_add_eq_sub_sub, sub_eq_add_neg _ ⁅_, _⁆]
  exact congrArg (_ + ·) (neg_sub _ _).symm

/-- The curvature in the direction of the time is a smooth path of one-forms. -/
theorem isSmooth_curvature_cylinder_zero : F.forms.cylinder.IsSmooth fun p =>
    WithLp.toLp 2 fun i => F.cylinder.curvature A 0 i.succ p := by
  have h1 := hA.isSmooth_apply_zero
  have h2 := hA.isConnectionPath_timeSlice.isSmooth
  have h3 := (MetricBundle.isSmooth_forms_cylinder_iff.1 (hA.covForm h1 fun p => hA.2 p 0).1).2
  convert h2.cylinder_deriv_zero.sub h3 using 2 with p
  ext i : 1
  rw [PiLp.toLp_apply, hA.curvature_cylinder_zero_eq,
    MetricBundle.cylinder_deriv_zero (h2.isDiffAt p), PiLp.sub_apply, PiLp.sub_apply]
  congr 1
  exact congrArg (· + _) (MetricBundle.cylinder_deriv_succ (h1.isDiffAt p) i).symm

/-- The square of the curvature in the direction of the time is continuous. -/
theorem continuous_sum_sq_curvature_zero :
    Continuous fun p => ∑ i : Fin n, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2 := by
  refine (hA.isSmooth_curvature_cylinder_zero.continuous_norm.pow 2).congr fun p => ?_
  rw [Pi.pow_apply, PiLp.norm_sq_eq_of_L2]

end QuaternionBundle.IsConnection

variable [T2Space N] [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  (S : SliceTerm F) {A : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

namespace SliceTerm

/-- **The derivative of the function of a slice term** along the slices of a connection. -/
theorem hasDerivAt_function_timeSlice (hA : F.cylinder.IsConnection A) (t : ℝ) :
    HasDerivAt (fun s => S.function (timeSlice A s))
      (∫ y, ∑ i : Fin 3, ⟪S.toFun (timeSlice A t) y i, F.cylinder.curvature A 0 i.succ (t, y)⟫
        ∂T.volume) t := by
  have hp := hA.isConnectionPath_timeSlice
  have hS := S.isConnection (hp.isConnection t)
  have hξ := hA.isSmooth_apply_zero.slice t
  have hi {f g : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : F.forms.IsSmooth f)
      (hg : F.forms.IsSmooth g) : Integrable (fun y => ⟪f y, g y⟫) T.volume :=
    (hf.contMDiff_inner hg).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 (y : N) : ⟪S.toFun (timeSlice A t) y, _root_.deriv (fun s => timeSlice A s y) t⟫ =
      ⟪S.toFun (timeSlice A t) y, WithLp.toLp 2 fun i => F.cylinder.curvature A 0 i.succ (t, y)⟫ +
        ⟪S.toFun (timeSlice A t) y, F.covForm (timeSlice A t) (fun y => A (t, y) 0) y⟫ := by
    rw [← inner_add_right]
    congr 1
    ext i : 1
    exact (sub_add_cancel _ _).symm.trans
      (congrArg (· + _) (hA.curvature_cylinder_zero_eq (t, y) i).symm)
  have h2 := S.hasDerivAt_function t hp
  simp only [h1] at h2
  rw [integral_add (hi hS.1 (hA.isSmooth_curvature_cylinder_zero.slice t))
    (hi hS.1 (((hp.isConnection t).covForm hξ fun y => hA.2 (t, y) 0).1)),
    S.integral_inner_covForm (hp.isConnection t) hξ, add_zero] at h2
  exact h2

variable {a b : ℝ}

/-- **The energy identity** on a piece of the cylinder. -/
theorem integral_sum_sq_add (hA : F.cylinder.IsConnection A) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ y i,
      F.cylinder.selfDualCurvature A i (t, y) + S.toFun (timeSlice A t) y i = 0) :
    (∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 ∂T.volume) +
        (S.function (timeSlice A b) - S.function (timeSlice A a)) =
      ∫ t in a..b, ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume := by
  have hc {f : ℝ × N → ℝ} (hf : Continuous f) : Continuous fun t => ∫ y, f (t, y) ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t y => f (t, y)) hf isCompact_univ
  have h1 := hA.continuous_sum_sq_curvature_zero
  have h2 := QuaternionBundle.continuous_chargeDensity hA
  have h3 (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s => S.function (timeSlice A s))
      ((∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume) -
        ∫ y, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 ∂T.volume) t := by
    refine (S.hasDerivAt_function_timeSlice hA t).congr_deriv ?_
    have hi {f : ℝ × N → ℝ} (hf : Continuous f) : Integrable (fun y => f (t, y)) T.volume :=
      (hf.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (hi h2) (hi h1)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    rw [QuaternionBundle.chargeDensity, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_neg_right, ← real_inner_self_eq_norm_sq, ← inner_sub_right, real_inner_comm]
    congr 1
    have h4 : F.cylinder.curvature A 0 i.succ (t, y) +
        F.cylinder.curvature A (i + 1).succ (i + 2).succ (t, y) + _ = 0 := h t ht y i
    rw [← sub_eq_zero, ← h4]
    abel
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t ht => h3 t (by rwa [uIcc_of_le hab] at ht))
    (((hc h2).sub (hc h1)).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub ((hc h2).intervalIntegrable a b)
    ((hc h1).intervalIntegrable a b)] at h4
  linarith

/-- **The energy on a piece of the cylinder** is bounded by the charge. -/
theorem integral_sum_sq_le (hA : F.cylinder.IsConnection A) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ y i,
      F.cylinder.selfDualCurvature A i (t, y) + S.toFun (timeSlice A t) y i = 0) :
    ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 ∂T.volume ≤
      (∫ t in a..b, ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume) + 2 * S.bound := by
  have h1 := S.integral_sum_sq_add hA hab h
  have h2 (t : ℝ) := abs_le.1 (S.abs_function_le (hA.isConnectionPath_timeSlice.isConnection t))
  linarith [(h2 a).2, (h2 b).1]

end SliceTerm

end FurtherProofs.InstantonKnot
