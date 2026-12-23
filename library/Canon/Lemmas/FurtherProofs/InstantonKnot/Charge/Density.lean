/-
The density of the charge in the gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Turn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance

/-!
# The density of the charge

The density of the second Chern number of a connection is the same in all gauges.  It is continuous,
depends on the connection near the point only, and does not change under gauge transformations.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.chargeDensity_localForm`: the density in a gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.continuous_chargeDensity`: continuity.
* `FurtherProofs.InstantonKnot.QuaternionBundle.chargeDensity_eq_of_eventuallyEq`: gauge
  transformations near a point.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u : M → ℍ[ℝ]} {k : T.Index}

variable [BoundarylessManifold I M]

/-- **The density of the charge in a gauge.** -/
theorem chargeDensity_localForm (hA : F.IsConnection A) (x : T.piece k) :
    PropertyP.chargeDensity (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) x =
      F.chargeDensity A x := by
  have h := sum_inner_turn (T.turn k x) (F := fun a b => F.turn k x (F.curvature A a b x))
    (fun i j => by rw [F.curvature_swap, map_neg])
    fun i j => (sum_turn_curvature (hA.1.isDiffAt _) i j).symm
  rw [PropertyP.chargeDensity, chargeDensity, h,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2, one_mul]
  simp only [(F.turn k x).inner_map_map]

/-- The density of the charge is continuous. -/
theorem continuous_chargeDensity (hA : F.IsConnection A) : Continuous (F.chargeDensity A) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := PropertyP.continuous_chargeDensity (T.isLocalFrameOn_gaugeFrame (T.index x))
    fun i => ((isConnection_iff.1 hA (T.index x)) i).1
  rw [show PropertyP.chargeDensity _ _ = _ from funext (chargeDensity_localForm hA)] at h
  exact ((T.isOpen_source _).isOpenEmbedding_subtypeVal.continuousAt_iff
    (x := ⟨x, T.mem_source_index x⟩)).1 h.continuousAt

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The form in a gauge depends on the connection near the point. -/
theorem localForm_eventuallyEq {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {k : T.Index} {x : T.piece k}
    (h : A =ᶠ[𝓝 (x : M)] B) (i : Fin n) : F.localForm k A i =ᶠ[𝓝 x] F.localForm k B i := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  simp [localForm, hy]

omit [BoundarylessManifold I M] in
/-- The curvature at a point depends on the connection near the point. -/
theorem curvature_congr {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : M} (h : A =ᶠ[𝓝 x] B) (i j : Fin n) :
    F.curvature A i j x = F.curvature B i j x := by
  simp only [curvature, PropertyP.curvature_congr (T.isLocalFrameOn_gaugeFrame (T.index x))
    (localForm_eventuallyEq (F := F) (x := ⟨x, T.mem_source_index x⟩) h)]

omit [BoundarylessManifold I M] in
/-- The density of the charge at a point depends on the connection near the point. -/
theorem chargeDensity_congr {x : M} (h : A =ᶠ[𝓝 x] B) :
    F.chargeDensity A x = F.chargeDensity B x := by
  simp only [chargeDensity, curvature_congr h]

/-- **Gauge transformations near a point preserve the density.** -/
theorem chargeDensity_eq_of_eventuallyEq (hA : F.IsConnection A) {x : M} (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) (h : B =ᶠ[𝓝 x] F.gaugeTransform u A) :
    F.chargeDensity B x = F.chargeDensity A x :=
  (chargeDensity_congr h).trans (chargeDensity_gaugeTransform (hA.1.isDiffAt x) hu h0)

end FurtherProofs.InstantonKnot.QuaternionBundle
