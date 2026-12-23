/-
Riemannian metrics on manifolds with an orientation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented

/-!
# Frames of an orientation

Each oriented manifold has a Riemannian metric with orthonormal frames which are positive for the
orientation.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_isOriented`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (o : Manifold.Orientation I M)

/-- Near each point there are positive frames. -/
theorem exists_isLocalFrameOn_frameSign (h0 : 0 < finrank ℝ E) (x : M) :
    ∃ (U : Set M) (e : Fin (finrank ℝ E) → (y : M) → TangentSpace I y), IsOpen U ∧ x ∈ U ∧
      IsLocalFrameOn I E ∞ e U ∧ ∀ y ∈ U, frameSign (o.toFun y) (fun i => e i y) = 1 := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, h0⟩⟩
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    Basis.adjustToOrientation (finBasis ℝ E) (o.toFun x)
  have hb : b.orientation = o.toFun x := Basis.orientation_adjustToOrientation _ _
  let t := trivializationAt E (TangentSpace I) x
  obtain ⟨U, hU, hUo, hx⟩ := mem_nhds_iff.1 (inter_mem (o.locally_const x)
    ((chartAt H x).open_source.mem_nhds (mem_chart_source H x)))
  refine ⟨U, t.localFrame (b : Basis _ ℝ E), hUo, hx,
    (t.isLocalFrameOn_localFrame_baseSet I ∞ b).mono fun y hy => (hU hy).2, fun y hy => ?_⟩
  obtain ⟨⟨A, hA, hAo⟩, hy⟩ := hU hy
  have h1 (i) : (b.map A.symm) i = t.localFrame (b : Basis _ ℝ E) i y := by
    rw [Basis.map_apply, LinearEquiv.symm_apply_eq, hA]
    have h2 := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (𝕜 := ℝ) hy
    refine Eq.trans ?_ (congrArg (fun L : E →L[ℝ] E => L (t.localFrame (b : Basis _ ℝ E) i y)) h2)
    rw [t.localFrame_apply_of_mem_baseSet (b : Basis _ ℝ E) hy]
    have h3 := (t.linearEquivAt ℝ y hy).apply_symm_apply (b i)
    exact h3.symm.trans (congrFun (t.coe_linearMapAt_of_mem hy) _).symm
  rw [← funext h1]
  refine frameSign_basis_of_eq ?_
  rw [Basis.orientation_map, hb, ← hAo]
  exact (Orientation.map (Fin (finrank ℝ E)) A).symm_apply_apply _

/-- **Oriented manifolds have positive orthonormal frames.** -/
theorem MetricFrame.exists_isOriented [T2Space M] [SigmaCompactSpace M] (hn : finrank ℝ E = n)
    (h0 : 0 < n) : ∃ T : MetricFrame I M n, T.IsOriented o := by
  subst hn
  choose U e hU hx he hs using exists_isLocalFrameOn_frameSign o h0
  obtain ⟨s, hsc, hsU⟩ := countable_cover_nhds_of_sigmaCompact fun x => (hU x).mem_nhds (hx x)
  let C : PositiveCover I M (finrank ℝ E) :=
    { Index := s
      countable_index := hsc.to_subtype
      source := fun x => U x
      isOpen_source := fun x => hU x
      exists_mem_source := fun x => by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hsU.ge (mem_univ x))
        exact ⟨⟨y, hy⟩, hxy⟩
      frame := fun x => e x
      isLocalFrameOn := fun x => he x
      exists_change := fun x x' y hy hy' => exists_matrix_of_frameSign (hs x y hy) (hs x' y hy') }
  obtain ⟨g, -⟩ := C.exists_metric (A := ∅) (by simp) (K := ∅) isClosed_empty (by simp)
  refine ⟨(C.toFrameCover g).toMetricFrame, rfl, fun x => ?_⟩
  have hk := (C.toFrameCover g).mem_source_first x
  exact frameSign_sum_smul (hs _ x hk) (g.posDef_root hk).det_pos

end FurtherProofs.InstantonKnot
