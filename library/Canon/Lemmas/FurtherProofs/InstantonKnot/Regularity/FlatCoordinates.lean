/-
Coordinates of framed manifolds in vector spaces with frames which are constant outside a compact
set.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.FlatFrame

/-!
# Small balls in complete manifolds

A neighbourhood of a point of a framed manifold is identified with an open set of a vector space
with a frame which is constant outside a compact set.

## Main result

* `FurtherProofs.InstantonKnot.exists_isFrameIdentification_isFlatFrame`: the identification.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **A neighbourhood of a point** of a framed manifold is identified with an open set of a vector
space with a frame which is constant outside a compact set. -/
theorem exists_isFrameIdentification_isFlatFrame (he : IsLocalFrameOn I E ∞ e univ) (p : M) :
    ∃ (e' : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) (b : Basis ι ℝ E) (K : Set E)
      (j : OpenPartialHomeomorph E M), IsFlatFrame e' b K ∧ IsFrameIdentification e' e j ∧
        p ∈ j.target := by
  set φ := extChartAt I p
  set y₀ := φ p
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless p
  have hy₀ : y₀ ∈ φ.target := mem_extChartAt_target p
  set c : ι → E → E := fun i => chartVectorField (e i) p
  have hc : ∀ i, ContDiffOn ℝ ∞ (c i) φ.target := fun i =>
    contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) p
  obtain ⟨b, hb, -⟩ := exists_basis_chartVectorField he p hy₀
  -- a ball in which the fields stay close to their values at the centre
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := E)
    (ι := ι)) b b.linearIndependent
  have hcont : ContinuousAt (fun y i => c i y) y₀ := continuousAt_pi.2 fun i =>
    (hc i).continuousOn.continuousAt (hT.mem_nhds hy₀)
  obtain ⟨r, hr, hrT⟩ : ∃ r > 0, Metric.ball y₀ r ⊆
      φ.target ∩ {y | (fun i => c i y) ∈ Metric.ball (b : ι → E) ε} :=
    Metric.mem_nhds_iff.1 (inter_mem (hT.mem_nhds hy₀) (hcont.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by
        rw [show (fun i => c i y₀) = b from funext fun i => (hb i).symm]
        exact Metric.mem_ball_self hε))))
  let χ : ContDiffBump y₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχs : tsupport χ ⊆ Metric.ball y₀ r := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hr)
  set X : ι → E → E := fun i y => b i + χ y • (c i y - b i)
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i => contDiff_const.add
    (DiracSystem.contDiff_smul_of_contDiffOn hT χ.contDiff
      (hχs.trans fun y hy => (hrT hy).1) ((hc i).sub contDiffOn_const))
  have hli : ∀ y, LinearIndependent ℝ fun i => X i y := fun y => by
    refine hεS ?_
    by_cases hy : y ∈ Metric.ball y₀ r
    · have h1 : ((1 - χ y) • (b : ι → E) + χ y • fun i => c i y) ∈ Metric.ball (b : ι → E) ε :=
        convex_ball (b : ι → E) ε (Metric.mem_ball_self hε) (hrT hy).2
          (sub_nonneg.2 χ.le_one) χ.nonneg (sub_add_cancel _ _)
      refine (congrArg (· ∈ Metric.ball (b : ι → E) ε) (funext fun i => ?_)).mpr h1
      show b i + χ y • (c i y - b i) = (1 - χ y) • b i + χ y • c i y
      module
    · have h1 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hχs h)
      refine (congrArg (· ∈ Metric.ball (b : ι → E) ε) (funext fun i => ?_)).mpr
        (Metric.mem_ball_self hε)
      show b i + χ y • (c i y - b i) = b i
      rw [h1, zero_smul, add_zero]
  let κ : OpenPartialHomeomorph M E :=
    { toPartialEquiv := φ
      open_source := isOpen_extChartAt_source p
      open_target := hT
      continuousOn_toFun := continuousOn_extChartAt p
      continuousOn_invFun := continuousOn_extChartAt_symm p }
  refine ⟨X, b, Metric.closedBall y₀ r, κ.symm.restrOpen (Metric.ball y₀ (r / 4))
    Metric.isOpen_ball, ⟨⟨fun {y} _ => hli y, fun {y} _ => ?_, fun i => ?_⟩,
    isCompact_closedBall y₀ r, fun {y} i hy => ?_⟩, ⟨?_, ?_, fun y hy i => ?_⟩, ?_⟩
  · have h1 := (hli y).span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm
    exact h1.ge
  · exact (contMDiff_vectorSpace_iff_contDiff.2 (hX i)).contMDiffOn
  · have h1 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hy (Metric.ball_subset_closedBall (hχs h))
    show b i + χ y • (c i y - b i) = b i
    rw [h1, zero_smul, add_zero]
  · exact (contMDiffOn_extChartAt_symm p).mono inter_subset_left
  · exact (contMDiffOn_extChartAt (x := p)).mono fun x hx => by
      rw [← extChartAt_source I]
      exact hx.1
  · have h1 : X i y = c i y := by
      show b i + χ y • (c i y - b i) = c i y
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2), one_smul,
        add_sub_cancel]
    exact (congrArg (mfderiv 𝓘(ℝ, E) I φ.symm y) h1).trans
      (mfderiv_extChartAt_symm_chartVectorField (e i) p hy.1)
  · exact ⟨mem_extChartAt_source p, Metric.mem_ball_self (by positivity)⟩

end FurtherProofs.InstantonKnot
