/-
The gradient of an invariant function of connections is orthogonal to the gauge orbits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeVariation

/-!
# Gradients and gauge orbits

A slice term is the gradient of a function of the connections which is invariant under gauge
transformations.  So it is orthogonal to the covariant derivatives of imaginary functions, and the
derivative of the function along a path of connections does not depend on the component of the path
in the direction of the time.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.deriv_gaugeTransform_cayley`: the velocity of a
  path in a gauge orbit.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnectionPath.gaugeTransform`: the transforms
  of a path.
* `FurtherProofs.InstantonKnot.SliceTerm.integral_inner_covForm`: the gradient is orthogonal to
  the orbits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (cayley cayleyInv conjugation conjugation_apply hasFDerivAt_cayley
  norm_cayley)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] [T2Space N]

/-- The derivative of the Cayley transform of a line. -/
private theorem hasDerivAt_cayley_smul (v : ℍ[ℝ]) :
    HasDerivAt (fun t : ℝ => cayley 1 (t • v)) ((-2 : ℝ) • v.im) 0 := by
  have h1 := (hasFDerivAt_cayley 1 ((0 : ℝ) • v)).comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).smul_const v)
  refine h1.congr_deriv ?_
  simp [cayleyInv, ← PropertyP.starProjection_orthogonal_one]

/-- The derivative of the differentials of the Cayley transform along a line. -/
private theorem hasDerivAt_fderiv_cayley_smul (v z : ℍ[ℝ]) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (cayley 1) (t • v) (t • z)) ((-2 : ℝ) • z.im) 0 := by
  have h1 : Continuous fun t : ℝ => fderiv ℝ (cayley 1) (t • v) z :=
    (((contDiff_top_cayley 1).continuous_fderiv (by simp)).comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const
  have h2 : fderiv ℝ (cayley 1) ((0 : ℝ) • v) z = (-2 : ℝ) • z.im := by
    rw [(hasFDerivAt_cayley 1 _).fderiv]
    simp [cayleyInv, ← PropertyP.starProjection_orthogonal_one]
  rw [hasDerivAt_iff_tendsto_slope, ← h2]
  refine (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module, zero_smul ℝ z, map_zero, sub_zero, sub_zero, map_smul, smul_smul,
    inv_mul_cancel₀ ht, one_smul]

section Variation

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : N → ℍ[ℝ]} {x : N}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] [T2Space N] in
/-- **The velocity of the gauge transforms** by the Cayley transforms of a line is a covariant
derivative. -/
theorem QuaternionBundle.deriv_gaugeTransform_cayley (hξ : F.IsDiffAt ξ x) :
    _root_.deriv (fun t : ℝ => F.gaugeTransform (fun y => cayley 1 (t • ξ y)) A x) 0 =
      WithLp.toLp 2 fun i => (-2 : ℝ) • (F.covForm A ξ x i).im := by
  suffices h : ∀ i, HasDerivAt
      (fun t : ℝ => F.gaugeTransform (fun y => cayley 1 (t • ξ y)) A x i)
      ((-2 : ℝ) • (F.covForm A ξ x i).im) 0 from
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.2 h)).deriv
  intro i
  have h4 (t : ℝ) : F.gaugeTransform (fun y => cayley 1 (t • ξ y)) A x i =
      star (cayley 1 (t • ξ x)) * A x i * cayley 1 (t • ξ x) +
        star (cayley 1 (t • ξ x)) *
          fderiv ℝ (cayley 1) (t • ξ x) (t • F.deriv i ξ x) := by
    have h5 : (cayley 1 (t • ξ x))⁻¹ = star (cayley 1 (t • ξ x)) := by
      rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, norm_cayley, mul_one, inv_one,
        one_smul]
    have h6 : F.deriv i (fun y => cayley 1 (t • ξ y)) x =
        fderiv ℝ (cayley 1) (t • ξ x) (t • F.deriv i ξ x) := by
      rw [← MetricBundle.deriv_const_smul hξ t]
      exact (F.isParallelMap_cayley 1).deriv
        (MetricBundle.IsDiffAt.smul mdifferentiableAt_const hξ) i
    rw [QuaternionBundle.gaugeTransform_apply, h5, h6]
  simp only [h4]
  have h5 := hasDerivAt_cayley_smul (ξ x)
  have h6 := conjugation.hasFDerivAt.comp_hasDerivAt 0 h5
  have h7 := hasDerivAt_fderiv_cayley_smul (ξ x) (F.deriv i ξ x)
  refine (((h6.mul_const (A x i)).mul h5).add (h6.mul h7)).congr_deriv ?_
  have h8 : cayley 1 0 = 1 := by simp [cayley, cayleyInv, two_smul]
  simp only [Function.comp_apply, zero_smul, h8, map_zero, mul_zero, zero_add, conjugation_apply,
    star_one, one_mul, mul_one, QuaternionBundle.covForm_apply, Ring.lie_def]
  generalize A x i = a
  generalize ξ x = v
  generalize F.deriv i ξ x = z
  ext <;> simp <;> ring

end Variation

section Path

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : ℝ × N → ℍ[ℝ]}

/-- **The transforms of a path of connections** by a path of gauge transformations. -/
theorem QuaternionBundle.IsConnectionPath.gaugeTransform (hA : F.IsConnectionPath A)
    (hu : u ∈ F.cylinder.gaugeGroup) :
    F.IsConnectionPath fun t => F.gaugeTransform (fun y => u (t, y)) (A t) := by
  set B : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] :=
    fun p => WithLp.toLp 2 (Fin.cons 0 (A p.1 p.2))
  have hB : F.cylinder.IsConnection B :=
    ⟨MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero, hA.isSmooth⟩,
      fun p => Fin.cases rfl (hA.re_eq_zero p.1 p.2)⟩
  have h1 (p : ℝ × N) (i : Fin n) : F.cylinder.gaugeTransform u B p i.succ =
      F.gaugeTransform (fun y => u (p.1, y)) (A p.1) p.2 i :=
    congrArg (fun v => (u p)⁻¹ * A p.1 p.2 i * u p + (u p)⁻¹ * v)
      (MetricBundle.cylinder_deriv_succ (hu.1.isDiffAt p) i)
  have h2 := hB.gaugeTransform hu
  refine ⟨?_, fun t x i => (congrArg QuaternionAlgebra.re (h1 (t, x) i)).symm.trans (h2.2 _ _)⟩
  have h3 := (MetricBundle.isSmooth_forms_cylinder_iff.1 h2.1).2
  simp only [h1] at h3
  exact h3

end Path

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ξ : N → ℍ[ℝ]}

/-- **The gradient is orthogonal to the gauge orbits.** -/
theorem SliceTerm.integral_inner_covForm (hA : F.IsConnection A) (hξ : F.IsSmooth ξ) :
    ∫ x, ⟪S.toFun A x, F.covForm A ξ x⟫ ∂T.volume = 0 := by
  set u : ℝ × N → ℍ[ℝ] := fun p => cayley 1 (p.1 • ξ p.2) with hu
  have hu1 : u ∈ F.cylinder.gaugeGroup := by
    refine ⟨(F.cylinder.isParallelMap_cayley 1).isSmooth (contDiff_top_cayley 1)
      (MetricBundle.IsSmooth.smul contMDiff_fst fun k => ?_), fun p => norm_cayley _ _⟩
    exact (hξ k).comp contMDiff_snd.contMDiffOn fun _ hp => hp
  have h1 := S.hasDerivAt_function 0 (hA.path.gaugeTransform hu1)
  have h2 (t : ℝ) : S.function (F.gaugeTransform (fun y => u (t, y)) A) = S.function A :=
    S.function_gaugeTransform hA ⟨hu1.1.slice t, fun _ => hu1.2 _⟩
  simp only [h2] at h1
  have h5 (x : N) : _root_.deriv (fun t => F.gaugeTransform (fun y => u (t, y)) A x) 0 =
      WithLp.toLp 2 fun i => (-2 : ℝ) • (F.covForm A ξ x i).im :=
    QuaternionBundle.deriv_gaugeTransform_cayley (hξ.isDiffAt x)
  have h6 : F.gaugeTransform (fun y => u (0, y)) A = A := by
    have h7 : (fun y => u (0, y)) = 1 := funext fun y => by
      simp [hu, cayley, cayleyInv, two_smul]
    rw [h7, QuaternionBundle.gaugeTransform_one]
  have h7 (x : N) : ⟪S.toFun A x, WithLp.toLp 2 fun i => (-2 : ℝ) • (F.covForm A ξ x i).im⟫ =
      -2 * ⟪S.toFun A x, F.covForm A ξ x⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h8 := (SliceTerm.isConnection (S := S) hA).2 x i
    rw [real_inner_smul_right, Quaternion.inner_def, Quaternion.inner_def]
    simp [h8]
    ring
  have h8 := h1.unique (hasDerivAt_const (0 : ℝ) (S.function A))
  simp only [h5, h6, h7, integral_const_mul] at h8
  linarith

end FurtherProofs.InstantonKnot
