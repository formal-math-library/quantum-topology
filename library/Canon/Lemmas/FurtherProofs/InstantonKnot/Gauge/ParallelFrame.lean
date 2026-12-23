/-
Parallel frames of flat manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Green

/-!
# Parallel frames

A parallel frame of a flat manifold has no turns between its gauges and no connection forms.  So the
components of one-forms with values in a bundle are sections, and so are the derivatives of sections
along the vectors of the frame.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel T`: the orthonormal frame is parallel.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.isParallel_proj`: the components of
  one-forms.
* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.cylinder`: cylinders.
* `FurtherProofs.InstantonKnot.MetricFrame.IsParallel.integral_inner_deriv`: integration by parts.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **A parallel frame**: the gauges agree, and the connection forms vanish. -/
structure MetricFrame.IsParallel (T : MetricFrame I M n) : Prop where
  turn {k : T.Index} {x : M} (hk : x ∈ T.source k) : T.turn k x = 1
  connection {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin n) : T.connection k i x = 0

namespace MetricFrame.IsParallel

variable [FiniteDimensional ℝ E] {T : MetricFrame I M n} (hT : T.IsParallel)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V)
include hT

/-- **The components of one-forms** are sections. -/
theorem isParallel_proj (i : Fin n) :
    InstantonKnot.IsParallel F.forms F (PiLp.projₗ 2 (fun _ : Fin n => V) i) where
  turn hk a := by simp [MetricBundle.forms_turn_apply, hT.turn hk, Matrix.one_apply]
  form hk j a := by simp [MetricBundle.forms_form_apply, hT.connection hk]

/-- The cylinder has a parallel frame, too. -/
theorem cylinder [BoundarylessManifold I M] : T.cylinder.IsParallel where
  turn {k p} hk := by
    show cylinderTurn (T.turn k p.2) = 1
    rw [hT.turn hk]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.one_apply, Fin.ext_iff]
  connection {k p} hk i := by
    ext j m
    refine Fin.cases (T.cylinder_connection_left_zero hk i m) (fun j => ?_) j
    refine Fin.cases (T.cylinder_connection_right_zero hk i j.succ) (fun m => ?_) m
    refine Fin.cases (T.cylinder_connection_zero hk j.succ m.succ) (fun i => ?_) i
    rw [T.cylinder_connection_succ hk, hT.connection hk]
    rfl

omit hT in
/-- **The components of the values of the deformation operator** are sections. -/
theorem isParallel_values_proj {T : MetricFrame I M 4} (hT : T.IsParallel) (F : MetricBundle T V)
    (i : Fin 4) : InstantonKnot.IsParallel F.values F (PiLp.projₗ 2 (fun _ : Fin 4 => V) i) where
  turn {k x} hk a := by
    have h : PropertyP.valueTurn (T.turn k x) = 1 := by
      rw [valueTurn_eq_sum (T.turn_mem k x), hT.turn hk]
      simp [Fin.sum_univ_succ, symbolMatrix]
    simp [MetricBundle.values_turn_apply, h, Matrix.one_apply]
  form hk j a := by simp [MetricBundle.values_form_apply, valueForm, hT.connection hk]

variable {f g : M → V} (hf : F.IsSmooth f) (hg : F.IsSmooth g)
include hf

/-- The derivatives along the vectors of the frame are smooth. -/
theorem isSmooth_deriv (i : Fin n) : F.IsSmooth (F.deriv i f) :=
  (hT.isParallel_proj F i).isSmooth (MetricBundle.isSmooth_gradient hf)

variable [BoundarylessManifold I M]

/-- The derivatives along the vectors of the frame commute up to the curvature. -/
theorem deriv_deriv_sub (i j : Fin n) (x : M) :
    F.deriv i (F.deriv j f) x - F.deriv j (F.deriv i f) x = F.curvatureMap i j x (f x) := by
  have h (i j : Fin n) : F.deriv i (F.deriv j f) x = F.forms.deriv i (F.gradient f) x j :=
    (hT.isParallel_proj F j).deriv ((MetricBundle.isSmooth_gradient hf).isDiffAt x) i
  rw [h, h, ← MetricBundle.extDeriv_gradient (hf.isSmoothAt x)]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]
include hg

/-- **Integration by parts** along a vector of the frame. -/
theorem integral_inner_deriv (i : Fin n) :
    ∫ x, ⟪F.deriv i f x, g x⟫ ∂T.volume = -∫ x, ⟪f x, F.deriv i g x⟫ ∂T.volume := by
  set γ : Fin n → V →L[ℝ] V := fun j => if j = i then .id ℝ V else 0 with hγ
  have h1 (j : Fin n) (v : V) : γ j v = if j = i then v else 0 := by
    simp only [hγ]
    split_ifs <;> rfl
  have h2 (j : Fin n) (v : V) : ContinuousLinearMap.adjoint (γ j) v = if j = i then v else 0 :=
    ext_inner_right ℝ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_left, h1]
      split_ifs <;> simp
  have h : IsParallelSymbol F F γ := by
    refine isParallelSymbol_iff.2 ((congrArg (InstantonKnot.IsParallel F.forms F)
      (LinearMap.ext fun a => ?_)).mp (hT.isParallel_proj F i))
    simp [symbolMap_apply, h1]
  simpa [h1, h2] using h.integral_inner hf hg (.inl (.of_compactSpace f))

end MetricFrame.IsParallel

end FurtherProofs.InstantonKnot
