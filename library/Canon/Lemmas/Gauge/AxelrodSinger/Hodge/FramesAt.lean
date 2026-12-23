/-
Adjoint frames through a given section, and the symmetry of the twisted operator.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Frames
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ContinuousIntegral

/-!
# Frames through a given parallel section

Orthonormal parallel frames may be chosen to have a given parallel section as the frame of one
of its points, and the twisted `d + δ` is symmetric for the integral of the inner product at the
points.

## Main results

* `Gauge.AxelrodSinger.exists_adjointFrames_eq_at`: frames with a given section at a point.
* `Gauge.AxelrodSinger.volumeIntegral_flatInner_flatOperator`: the symmetry.
-/

open Set MeasureTheory Module Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}

/-- **An invariant inner product has frames with a given parallel section at a point.** -/
theorem exists_adjointFrames_eq_at
    (hB : LinearMap.BilinForm.IsSymm B ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      IsInvariantUnderAdjointAction I G B)
    {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) {x₁ : M} (hx : x₁ ∈ U) :
    ∃ F : AdjointFrames Θ B, F.dom x₁ = U ∧ F.sec x₁ = s := by
  classical
  obtain ⟨F₀⟩ := nonempty_adjointFrames (Θ := Θ) hB
  refine ⟨⟨F₀.basis, F₀.orthonormal, F₀.invariant, Function.update F₀.dom x₁ U,
    Function.update F₀.sec x₁ s, fun x => ?_, fun x => ?_⟩,
    Function.update_self x₁ U F₀.dom, Function.update_self x₁ s F₀.sec⟩
  · rcases eq_or_ne x x₁ with rfl | h
    · rw [Function.update_self, Function.update_self]
      exact hs
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact F₀.isParallel x
  · rcases eq_or_ne x x₁ with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact F₀.mem x

end Frames

section Symmetry

variable [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {d : ℕ} {K : FlatFrames d M}

/-- **`d + δ` is symmetric for the integral of the inner product at the points.** -/
theorem volumeIntegral_flatInner_flatOperator (p q : (flatCharts g o K).sections) :
    volumeIntegral g o
        (flatInner g o (flatTuple (flatOperator g o K p)) (flatTuple q)) =
      volumeIntegral g o
        (flatInner g o (flatTuple p) (flatTuple (flatOperator g o K q))) := by
  let _ := (flatCharts g o K).normedAddCommGroup volume
  let _ := (flatCharts g o K).innerProductSpace volume
  rw [volumeIntegral_flatInner, volumeIntegral_flatInner]
  exact (isDirac_flatOperator g o K).isSymmetric p q

end Symmetry

end Gauge.AxelrodSinger

end
