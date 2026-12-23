/-
The derivatives of sections in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Piece

/-!
# Derivatives in a gauge

In a gauge a section is a function on a framed manifold, the domain of the gauge.  Its derivatives
along the frame of the gauge are the covariant derivatives of the section, turned to the gauge, less
the potential of the connection.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.gaugeForm`: the potential of the connection along the
  frame of a gauge.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.frameDeriv_read`: the derivatives of a section.
* `FurtherProofs.InstantonKnot.MetricBundle.turn_sum_deriv`: the principal part of an equation of
  first order.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {k : T.Index}

/-- The potential of the connection along the frame of a gauge. -/
def gaugeForm (F : MetricBundle T V) (k : T.Index) (i : Fin n) (x : M) : V →L[ℝ] V :=
  (∑ j, T.turn k x i j • F.form k j x).toContinuousLinearMap

/-- The value of the potential. -/
theorem gaugeForm_apply (k : T.Index) (i : Fin n) (x : M) (p : V) :
    F.gaugeForm k i x p = ∑ j, T.turn k x i j • F.form k j x p := by
  simp [gaugeForm]

/-- The potential is continuous. -/
theorem continuousOn_gaugeForm (F : MetricBundle T V) (k : T.Index) (i : Fin n) :
    ContinuousOn (F.gaugeForm k i) (T.source k) :=
  continuousOn_clm_apply.2 fun p => by
    simp only [gaugeForm_apply]
    exact (F.contMDiffOn_form k i p).continuousOn

variable {f : M → V} {x : T.piece k}

/-- **The derivatives of a section in a gauge.** -/
theorem frameDeriv_read (hf : F.IsDiffAt f x) (i : Fin n) :
    frameDeriv (T.gaugeFrame k) i (fun y => F.read k f y) x =
      ∑ j, T.turn k x i j • F.turn k x (F.deriv j f x) - F.gaugeForm k i x (F.read k f x) := by
  rw [T.frameDeriv_gaugeFrame k ((isDiffAt_iff x.2).1 hf), gaugeForm_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [turn_deriv x.2 hf, smul_add, add_sub_cancel_right]

/-- **The principal part of an equation** of first order in a gauge. -/
theorem turn_sum_deriv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
    (hγ : ∀ j p, F'.turn k x (γ j p) = ∑ i, T.turn k x i j • γ i (F.turn k x p))
    (hf : F.IsDiffAt f x) :
    F'.turn k x (∑ j, γ j (F.deriv j f x)) =
      ∑ i, γ i (frameDeriv (T.gaugeFrame k) i (fun y => F.read k f y) x) +
        ∑ i, γ i (F.gaugeForm k i x (F.read k f x)) := by
  rw [← Finset.sum_add_distrib, map_sum]
  simp only [hγ, frameDeriv_read hf, ← map_add, sub_add_cancel, map_sum, map_smul]
  exact Finset.sum_comm

end FurtherProofs.InstantonKnot.MetricBundle
