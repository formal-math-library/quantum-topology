/-
One-forms over an orbifold for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume

/-!
# One-forms for another metric of an orbifold

Let `G` be a field of matrices along an orbifold with frames, and consider the metric for which the
combinations of the frames with the rows of `G` are orthonormal.  A one-form has other components
along the new frames, but it is smooth, a connection or the transform of a connection for one metric
if and only if it is for the other.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.Stretch.components`: the components of a one-form along
  the new frames.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.inv`: the way back.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_components`: smooth one-forms.
* `FurtherProofs.Orbifold.QuaternionBundle.isConnection_components`: connections.
* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_components`: their transforms.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_stretch`: the curvature along the new frames.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.volume_stretch`: the volume.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} (G : T.Stretch) {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricFrame.Stretch

/-- The components along the new frames of the one-form with the components `a`. -/
def components (a : X → PiLp 2 fun _ : Fin n => V) (x : X) : PiLp 2 fun _ : Fin n => V :=
  WithLp.toLp 2 fun i => ∑ j, G.toFun x i j • a x j

/-- The components of a one-form along one vector of the new frames. -/
theorem components_apply (a : X → PiLp 2 fun _ : Fin n => V) (x : X) (i : Fin n) :
    G.components a x i = ∑ j, G.toFun x i j • a x j := rfl

/-- The components on the manifold over the orbifold. -/
theorem components_comp_proj (a : X → PiLp 2 fun _ : Fin n => V) :
    G.components a ∘ proj = G.cover.components (a ∘ proj) := rfl

/-- The determinant of the matrices is continuous. -/
theorem continuous_det : Continuous fun x => (G.toFun x).det :=
  (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 G.cover.continuous_det

variable [I.Boundaryless]

/-- The way back to the first metric. -/
def inv : (T.stretch G).Stretch where
  toFun x := (G.toFun x)⁻¹
  det_pos x := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (G.det_pos x)
  contMDiffOn := G.cover.inv.contMDiffOn

/-- The way back to the first components. -/
theorem components_inv (a : X → PiLp 2 fun _ : Fin n => V) :
    G.inv.components (G.components a) = a := by
  funext x
  ext i : 1
  have h := InstantonKnot.sum_mul_smul (G.toFun x)⁻¹ (G.toFun x) (fun j => a x j) i
  rw [Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit] at h
  refine h.symm.trans ?_
  simp [Matrix.one_apply]

/-- The way back is inverse to the change of the components on both sides. -/
theorem components_components_inv (a : X → PiLp 2 fun _ : Fin n => V) :
    G.components (G.inv.components a) = a := by
  funext x
  ext i : 1
  have h := InstantonKnot.sum_mul_smul (G.toFun x) (G.toFun x)⁻¹ (fun j => a x j) i
  rw [Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit] at h
  refine h.symm.trans ?_
  simp [Matrix.one_apply]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- **The volume of the other metric.** -/
theorem volume_stretch : (T.stretch G).volume =
    T.volume.withDensity fun x => ENNReal.ofReal (G.toFun x).det⁻¹ := by
  have hp : Measurable (proj : Cover I X → X) := continuous_proj.measurable
  have hm : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
    G.continuous_det.measurable.inv.ennreal_ofReal
  ext s hs
  rw [volume, Measure.map_apply hp hs, withDensity_apply _ hs, volume, setLIntegral_map hs hm hp,
    show (T.stretch G).cover.volume = _ from G.cover.volume_stretch,
    restrict_withDensity (measurableSet_range_of_section hp measurable_lift proj_lift),
    withDensity_apply _ (hp hs)]
  rfl

end MetricFrame.Stretch

namespace MetricBundle

variable [I.Boundaryless] (F : MetricBundle T V)

/-- The covariant derivative along the new frames. -/
theorem gradient_stretch (f : X → V) : (F.stretch G).gradient f = G.components (F.gradient f) := by
  funext x
  ext i : 1
  exact F.deriv_stretch G i f x

variable [FiniteDimensional ℝ V] {a : X → PiLp 2 fun _ : Fin n => V}

/-- One-forms which are smooth at a point do not depend on the metric. -/
theorem isSmoothAt_components {x : X} :
    (F.stretch G).forms.IsSmoothAt (G.components a) x ↔ F.forms.IsSmoothAt a x :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  F.cover.isSmoothAt_components G.cover

/-- **Smooth one-forms do not depend on the metric.** -/
theorem isSmooth_components :
    (F.stretch G).forms.IsSmooth (G.components a) ↔ F.forms.IsSmooth a :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  F.cover.isSmooth_components G.cover

end MetricBundle

namespace QuaternionBundle

variable [I.Boundaryless] (F : QuaternionBundle T) {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Transforms of a connection do not depend on the metric.** -/
theorem gaugeTransform_components (u : X → ℍ[ℝ]) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (F.stretch G).gaugeTransform u (G.components A) = G.components (F.gaugeTransform u A) := by
  funext x
  ext i : 1
  have h : (F.stretch G).deriv i u x = ∑ j, G.toFun x i j • F.deriv j u x :=
    F.toMetricBundle.deriv_stretch G i u x
  simp only [gaugeTransform_apply, h, G.components_apply, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Connections do not depend on the metric.** -/
theorem isConnection_components : (F.stretch G).IsConnection (G.components A) ↔ F.IsConnection A :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  isConnection_comp_proj_iff.symm.trans
    ((F.onCover.isConnection_components G.cover).trans isConnection_comp_proj_iff)

/-- **The curvature along the new frames.** -/
theorem curvature_stretch {T : MetricFrame I X 4} (F : QuaternionBundle T) (G : T.Stretch)
    {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X} (hA : F.forms.IsSmoothAt A x) (i j : Fin 4) :
    (F.stretch G).curvature (G.components A) i j x =
      PropertyP.rotated (G.toFun x) (fun a b => F.curvature A a b x) i j := by
  have h := F.onCover.curvature_stretch G.cover hA i j
  rwa [G.cover_toFun, Function.comp_apply, proj_lift] at h

end QuaternionBundle

end FurtherProofs.Orbifold
