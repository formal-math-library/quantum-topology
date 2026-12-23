/-
The gradient of an invariant function of connections is orthogonal to the gauge orbits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceGradient
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GaugeVariation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Gradients and gauge orbits

A slice term is the gradient of a function of the connections which is invariant under gauge
transformations.  So it is orthogonal to the covariant derivatives of imaginary functions, and the
derivative of the function along a path of connections does not depend on the component of the path
in the direction of the time.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.gaugeTransform`: the transforms
  of a path.
* `FurtherProofs.Orbifold.SliceTerm.integral_inner_covForm`: the gradient is orthogonal to
  the orbits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (cayley cayleyInv conjugation conjugation_apply hasFDerivAt_cayley
  norm_cayley)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle
open FurtherProofs.InstantonKnot (contDiff_top_cayley)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [I.Boundaryless]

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

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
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
      WithLp.toLp 2 fun i => (-2 : ℝ) • (F.covForm A ξ x i).im := by
    have h3 := InstantonKnot.QuaternionBundle.deriv_gaugeTransform_cayley (F := F.onCover)
      (A := A ∘ proj) (hξ.isDiffAt x).lift
    have h4 (t : ℝ) : F.gaugeTransform (fun y => u (t, y)) A x =
        F.onCover.gaugeTransform (fun y => cayley 1 (t • ξ (proj y))) (A ∘ proj) (lift x) := by
      ext i : 1
      rw [gaugeTransform_apply, InstantonKnot.QuaternionBundle.gaugeTransform_apply,
        Function.comp_apply, proj_lift]
      rfl
    simp only [h4]
    refine h3.trans (congrArg _ (funext fun i => ?_))
    rw [covForm_apply, InstantonKnot.QuaternionBundle.covForm_apply, Function.comp_apply,
      Function.comp_apply, proj_lift]
    rfl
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

end FurtherProofs.Orbifold
