/-
The volume of small balls in the spaces of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitBalls

/-!
# The volume of small balls in a space of solutions

The volume of a small ball in a space of regular solutions of dimension `k` is at most a multiple of
the `k`-th power of its radius, with a factor that depends on `k` only.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.exists_forall_measure_ball_le`
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K] {k : ℕ} {C : ℝ≥0}

omit [P.problem.IsInvariant K] in
/-- The coordinates of a solution are at most its distance. -/
private theorem norm_coordinates_le (hC : F.imaginaryForms.IsEmbedded C)
    (z w : P.problem.SolutionSpace K) (hz : P.IsRegularPoint k z.field) :
    ENNReal.ofReal ‖Problem.coordinates k z w‖ ≤ edist w z := by
  by_cases h : edist z w = ⊤
  · rw [edist_comm, h]
    exact le_top
  obtain ⟨D, hD⟩ := exists_ae_eq_sub h
  have h1 : ‖D‖ₑ ≤ edist w z := by
    have h2 : eLpNorm D 2 T.volume = eLpNorm (fun x => w.field x - z.field x) 2 T.volume :=
      eLpNorm_congr_norm_ae (hD.mono fun x hx => (toForm.norm_map _).symm.trans (congrArg norm hx))
    rw [Lp.enorm_def, h2, Problem.SolutionSpace.edist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  refine le_trans ?_ h1
  rw [coordinates_eq h, show F.theory.difference z.field w.field = D from Theory.difference_eq hD,
    ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [EuclideanSpace.norm_sq_eq]
  exact (hz.orthonormal z.isSolution.isField hC).sum_inner_products_le D

variable (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field)
  (hC : F.imaginaryForms.IsEmbedded C)
  {W : SliceSpaces F.theory Unit F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  (hW : ∀ a b, ⟪W.embedding () a, W.embedding () b⟫ = ⟪a, b⟫)
  (hS : P.problem.HasSlices W K F.boundedGaugeGroup
    fun z : P.problem.SolutionSpace K => (z.parameter, z.field))
include hreg hC hW hS

/-- **The volume of small balls** in a space of regular solutions. -/
theorem exists_forall_measure_ball_le
    {μ : Measure (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K))}
    (hμ : Problem.IsVolume k μ) (q : OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ d ≤ δ, μ {p | edist p q < d} ≤ ballFactor k * d ^ k := by
  obtain ⟨z, rfl⟩ := q.exists_mk_eq
  obtain ⟨V, γ, h, s, hs, rfl⟩ := exists_isOrbitChart_coordinates hreg hC hS z
  exact h.exists_forall_measure_ball_le (hμ V γ h) hs
    (fun c hc => eventually_norm_coordinates_le hreg hC hW hS _ hc)
    (.of_forall fun y => norm_coordinates_le hC _ y (hreg _))

end FurtherProofs.InstantonKnot.Perturbation
