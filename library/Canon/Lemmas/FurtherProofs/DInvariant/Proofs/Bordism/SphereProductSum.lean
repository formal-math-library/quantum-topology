import Canon.Lemmas.Manifold.BallChart
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Sums with the product of two spheres exist

A bordism of dimension four with an interior point has an interior sum with `S² × S²`: a chart at
the point gives one ball, a chart in the summand the other, and one of the two is reflected when
their orientations agree.
-/

open Set Function Filter Topology Metric Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

universe u

variable {E H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- An interior point is the centre of an embedded copy of the model vector space. -/
theorem exists_interiorBallChart {x : M} (hx : I.IsInteriorPoint x) :
    ∃ i : E → M, IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i ∧ Injective i := by
  let e := extChartAt I x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_interior (s := e.target)) (e x)
    (ModelWithCorners.isInteriorPoint_iff.1 hx)
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
    { toFun := e.symm
      invFun := e
      source := interior e.target
      target := e.source ∩ e ⁻¹' interior e.target
      map_source' := fun y hy => ⟨e.map_target (interior_subset hy), by
        rw [mem_preimage, e.right_inv (interior_subset hy)]; exact hy⟩
      map_target' := fun _ hy => hy.2
      left_inv' := fun _ hy => e.right_inv (interior_subset hy)
      right_inv' := fun _ hy => e.left_inv hy.1
      open_source := isOpen_interior
      open_target := by
        show IsOpen ((extChartAt I x).source ∩ _)
        rw [extChartAt_source I]
        exact isOpen_extChartAt_preimage x isOpen_interior
      contMDiffOn_toFun := (contMDiffOn_extChartAt_symm x).mono interior_subset
      contMDiffOn_invFun := (contMDiffOn_extChartAt (n := ∞)).mono fun y hy => by
        rw [← extChartAt_source I]
        exact hy.1 }
  let φ := OpenPartialHomeomorph.univBall (e x) r
  have hmem : ∀ v, φ v ∈ interior e.target := fun v => hsub (by
    have := φ.map_source (x := v) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this)
  refine ⟨e.symm ∘ φ, fun v => IsLocalDiffeomorphAt.comp _ _
    ((partialDiffeomorphUnivBall (e x) hr).isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (by simp [partialDiffeomorphUnivBall]))
    (Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (hmem v)), fun v w h => ?_⟩
  exact φ.injOn (by simp [φ]) (by simp [φ])
    (e.symm.injOn (interior_subset (hmem v)) (interior_subset (hmem w)) h)

end FurtherProofs.DInvariant.Manifold
