/-
The Chern-Simons functional in a frame is the integral of the Chern-Simons form.
-/
import Canon.Gauge.ChernSimons
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.FrameVolume

/-!
# The Chern-Simons functional as the integral of a three-form

A connection over a framed 3-manifold is a form with values in `su(2)`.  The Chern-Simons functional
that `InstantonFloer.Closed.chernSimons` reads in the frame is the integral of the Chern-Simons form
of that connection.

## Main results

* `InstantonFloer.Closed.gauge_chernSimons_gaugeConnection`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix.Norms.L2Operator
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The Chern-Simons functional in a frame** is that of the same connection, read as a form with
values in `su(2)`: the integral of the Chern-Simons form for the orientation of the frame. -/
theorem gauge_chernSimons_gaugeConnection {A : Form M} (hA : IsConnection A) :
    Gauge.chernSimons o (gaugeConnection e hA) = (chernSimons e A : ℂ) := by
  set G := gaugeConnection e hA with hG
  have hform : Manifold.IsSmoothForm (𝓡 3) (Gauge.chernSimons.form G) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const
      ((G.smooth'.wedgeOne _ G.smooth'.extDeriv).add
        ((G.smooth'.wedgeOne _ (G.smooth'.wedgeOne _ G.smooth')).const_smul _))
  have hint := Manifold.integral_eq_integral_frameVolume_three (𝓡 3) o e.isFrame e.positive
    (hform.continuousInCharts (𝓡 3))
  rw [Gauge.chernSimons, hint]
  have hd : ∀ a x, Manifold.extDeriv (𝓡 3) G.toFun x ![e.toFun (a + 1) x, e.toFun (a + 2) x] =
      Quaternion.toMatrix (starCurvature e A a x - ⁅A (a + 1) x, A (a + 2) x⁆) := by
    intro a x
    have h := curvature_gaugeConnection (e := e) hA a x
    rw [← hG] at h
    change Manifold.extDeriv (𝓡 3) G.toFun x ![_, _] +
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
        G.toFun G.toFun x ![_, _] = _ at h
    rw [Manifold.wedgeOne_apply_one] at h
    rw [map_sub, Ring.lie_def, map_sub, map_mul, map_mul, ← h]
    simp [hG]
  have hpt : ∀ x, Gauge.chernSimons.form G x ![e.toFun 0 x, e.toFun 1 x, e.toFun 2 x] =
      ((-2 * ∑ a, ⟪A a x, starCurvature e A a x - (1 / 3 : ℝ) • ⁅A (a + 1) x, A (a + 2) x⁆⟫ : ℝ)
        : ℂ) := by
    intro x
    have hsw : Manifold.extDeriv (𝓡 3) G.toFun x ![e.toFun 0 x, e.toFun 2 x] =
        -Manifold.extDeriv (𝓡 3) G.toFun x ![e.toFun 2 x, e.toFun 0 x] := by
      have h := (Manifold.extDeriv (𝓡 3) G.toFun x).toAlternatingMap.map_swap
        ![e.toFun 2 x, e.toFun 0 x] (i := (0 : Fin 2)) (j := 1) (by decide)
      have e1 : (![e.toFun 2 x, e.toFun 0 x] ∘ Equiv.swap (0 : Fin 2) 1) =
          ![e.toFun 0 x, e.toFun 2 x] := by
        funext i
        fin_cases i <;> simp
      rw [e1] at h
      exact h
    have hcs : ∀ u v w, Gauge.chernSimons.form G x ![u, v, w] =
        (G x ![u] * Manifold.extDeriv (𝓡 3) G.toFun x ![v, w] -
          G x ![v] * Manifold.extDeriv (𝓡 3) G.toFun x ![u, w] +
            G x ![w] * Manifold.extDeriv (𝓡 3) G.toFun x ![u, v]).trace +
          2 * (G x ![u] * (G x ![v] * G x ![w] - G x ![w] * G x ![v])).trace := fun u v w => by
      refine (Gauge.Connection.csFormOf_apply Gauge.traceCLM_mul_comm (2 / 3) G x u v w).trans ?_
      simp only [Gauge.traceCLM_apply, Complex.real_smul]
      push_cast
      ring
    rw [hcs, hsw,
      show ![e.toFun 1 x, e.toFun 2 x] = ![e.toFun (0 + 1) x, e.toFun (0 + 2) x] from rfl,
      show ![e.toFun 2 x, e.toFun 0 x] = ![e.toFun (1 + 1) x, e.toFun (1 + 2) x] from rfl,
      show ![e.toFun 0 x, e.toFun 1 x] = ![e.toFun (2 + 1) x, e.toFun (2 + 2) x] from rfl,
      hd 0 x, hd 1 x, hd 2 x]
    have hG' : ∀ a, G.toFun x ![e.toFun a x] = Quaternion.toMatrix (A a x) := fun a =>
      gaugeConnection_apply_frame hA a x
    simp only [hG', ← map_mul, ← map_sub, ← map_neg, ← map_add,
      Quaternion.trace_toMatrix]
    simp only [Fin.sum_univ_three, Ring.lie_def, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
    push_cast
    simp [Quaternion.inner_def, (hA 0).2 x, (hA 1).2 x, (hA 2).2 x]
    ring
  simp only [hpt]
  rw [integral_complex_ofReal, integral_const_mul, chernSimons, l2Inner]
  push_cast
  simp only [Pi.sub_apply, Pi.smul_apply]
  ring

end InstantonFloer.Closed
