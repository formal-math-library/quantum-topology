/-
Smooth fields of linear maps between the fibres of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece

/-!
# Fields of linear maps

Every vector is, in a gauge near a point, the value of a smooth section.  So a field of linear maps
between the fibres of two metric bundles which carries smooth sections to smooth sections is smooth
in the gauges.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_read_eventuallyEq`: sections with given values
  in a gauge.
* `FurtherProofs.InstantonKnot.MetricBundle.contMDiffOn_turn_comp`: fields of linear maps in the
  gauges.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sections with a given value in a gauge** near a point. -/
theorem exists_read_eventuallyEq (F : MetricBundle T V) {x : M} (hx : x ∈ T.source k) (p : V) :
    ∃ u, F.IsSmooth u ∧ ∀ᶠ y in 𝓝 x, F.read k u y = p := by
  obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction I (⟨x, hx⟩ : T.piece k)) := inferInstance
  refine ⟨F.ofPiece k fun y => φ y • p, F.isSmooth_ofPiece (φ.contMDiff.smul contMDiff_const)
    φ.hasCompactSupport.smul_right, ?_⟩
  have h := (T.isOpen_source k).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩
  refine h ▸ mem_map.2 ?_
  filter_upwards [φ.eventuallyEq_one] with y hy
  exact (F.read_ofPiece (fun y => φ y • p) y).trans
    ((congrArg (· • p) (hy : φ y = 1)).trans (one_smul ℝ p))

/-- **Fields of linear maps in the gauges.** -/
theorem contMDiffOn_turn_comp {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {F : MetricBundle T V} {F' : MetricBundle T W} {Y : M → V →ₗ[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) (k : T.Index) (p : V) :
    ContMDiffOn I 𝓘(ℝ, W) ∞ (fun x => F'.turn k x (Y x ((F.turn k x).symm p))) (T.source k) := by
  intro x hx
  obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq hx p
  refine (((hY u hu).contMDiffAt hx).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h] with y hy
  rw [← hy]
  simp [MetricBundle.read]

end FurtherProofs.InstantonKnot.MetricBundle
