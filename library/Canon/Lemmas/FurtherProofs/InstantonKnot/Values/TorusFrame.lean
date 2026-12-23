/-
The orthonormal frame of the flat three-torus.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusStabiliser
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Frame

/-!
# The frame of the flat three-torus

The orthonormal frames of the charts of the flat three-torus are the coordinate fields, which
commute.  So the orthonormal frame is parallel.

## Main results

* `FurtherProofs.InstantonKnot.FrameCover.isParallel_toMetricFrame`: covers by equal frames whose
  fields commute.
* `FurtherProofs.InstantonKnot.TorusClasses.frame_frameCover`,
  `FurtherProofs.InstantonKnot.TorusClasses.isParallel_frameCover`: the three-torus.
-/

open scoped Manifold ContDiff
open Set Manifold GaugeAnalysis.TwistedTorus
open InstantonFloer.Admissible.TorusModel (atlas metric)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Parallel frames**: covers by equal frames whose fields commute. -/
theorem FrameCover.isParallel_toMetricFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {C : FrameCover I M n} {e : Fin n → (x : M) → TangentSpace I x}
    (he : ∀ k, ∀ x ∈ C.source k, ∀ i, C.frame k i x = e i x)
    (hc : ∀ i j x, VectorField.mlieBracket I (e i) (e j) x = 0) : C.toMetricFrame.IsParallel where
  turn {k x} hk := by
    have hb := C.mem_source_first x
    ext i j
    refine (C.turn_eq_coeff hk i j).trans ?_
    rw [he k x hk, ← he _ x hb,
      (C.isLocalFrameOn (C.first x)).coeff_apply_of_mem hb (C.frame (C.first x) i),
      ← (C.isLocalFrameOn (C.first x)).toBasisAt_coe hb i, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.one_apply]
  connection {k x} hk i := by
    have h1 (i : Fin n) : C.toMetricFrame.gauge k i =ᶠ[nhds x] e i := by
      filter_upwards [(C.isOpen_source k).mem_nhds hk] with y hy
      exact (C.frame_eq_sum hy i).symm.trans (he k y hy i)
    have h2 (a j m : Fin n) : C.toMetricFrame.bracket k a j m x = 0 := by
      rw [MetricFrame.bracket, (h1 a).mlieBracket_vectorField_eq (h1 j), hc, map_zero]
    ext j m
    simp [MetricFrame.connection, MetricFrame.leviCivita, h2]

namespace TorusClasses

/-- The positive square root of the unit matrix. -/
private theorem eq_one_of_mul_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (h : P * P = 1) : P = 1 := by
  refine sub_eq_zero.1 ((hP.add Matrix.PosDef.one).isUnit.mul_left_eq_zero.1 ?_)
  rw [sub_mul, mul_add, h, mul_one, one_mul, add_comm, sub_self]

/-- The orthonormal frame of a chart consists of the coordinate fields. -/
private theorem chartFrame_eq (hA : ∀ i, Convex ℝ (atlas.domain i)) {i : atlas.Index}
    {p : FlatTorus 3} (hp : p ∈ atlas.chart i '' atlas.domain i) (j : Fin 3) :
    Official.chartFrame (I := 𝓡 3) metric i j p = FlatTorus.torusFrame j p := by
  obtain ⟨L, hL, hs⟩ := Official.exists_equiv_coordinates (I := 𝓡 3) (hA i) hp
  obtain ⟨h1, h2⟩ := (Official.exists_root metric i).choose_spec.2 _
    (GaugeAnalysis.ConvexCharts.inv_spec hp).1
  have hr : Official.root metric i (GaugeAnalysis.ConvexCharts.inv atlas i p) = 1 :=
    eq_one_of_mul_self h1 (h2.trans inv_one)
  have hc : Official.column metric i j (GaugeAnalysis.ConvexCharts.inv atlas i p) =
      EuclideanSpace.single j 1 := by
    ext μ
    simp [Official.column, hr, Matrix.one_apply]
  rw [Official.chartFrame_eq metric L hL, hc]
  refine (hs _).trans ?_
  rw [show atlas.chart i = FlatTorus.proj from rfl, FlatTorus.mfderiv_proj]
  rfl

/-- The orthonormal frame of the flat three-torus consists of the coordinate fields. -/
theorem frame_frameCover (hA : ∀ i, Convex ℝ (atlas.domain i)) (j : Fin 3) (p : FlatTorus 3) :
    (Official.frameCover (I := 𝓡 3) metric isOriented_atlas hA).toMetricFrame.frame j p =
      FlatTorus.torusFrame j p :=
  chartFrame_eq hA ((Official.frameCover (I := 𝓡 3) metric isOriented_atlas hA).mem_source_first p)
    j

/-- **The frame of the flat three-torus is parallel.** -/
theorem isParallel_frameCover (hA : ∀ i, Convex ℝ (atlas.domain i)) :
    (Official.frameCover (I := 𝓡 3) metric isOriented_atlas hA).toMetricFrame.IsParallel :=
  FrameCover.isParallel_toMetricFrame (e := FlatTorus.torusFrame)
    (fun _ _ hx => chartFrame_eq hA hx) FlatTorus.mlieBracket_torusFrame

end TorusClasses

end FurtherProofs.InstantonKnot
