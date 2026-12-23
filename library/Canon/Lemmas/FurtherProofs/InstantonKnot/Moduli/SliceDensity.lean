/-
The density of the volume in parametrisations with gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsSmoothChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SliceChart

/-!
# The density of the volume in parametrisations with gauge fixing

The solutions near a given one are its sums with small forms.  The density of the volume is the
determinant of the derivatives of these forms, in coordinates of the tangent space.

## Main results

* `FurtherProofs.InstantonKnot.IsSliceChart.orbitDensity_eq`: the density.
* `FurtherProofs.InstantonKnot.IsSliceChart.exists_det_ne_zero`: it does not vanish near the given
  solution.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {k : ℕ} {r : ℝ}
  {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} {d : ℤ}

/-- **Regular solutions have a gap.** -/
theorem QuaternionBundle.Ends.IsRegularUpTo.exists_hasGap (hW : W.IsRegularUpTo P d) (hk : k ≤ d)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) : ∃ C, F.HasGap z.field C := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  exact Perturbation.IsRegularPoint.exists_hasGap (hW.isRegularPoint hk z) z.isSolution.isField
    (F.imaginaryForms.isEmbedded hC)

namespace IsSliceChart

omit [T2Space M] in
/-- **The density of the volume** is the determinant of the derivatives of the forms. -/
theorem orbitDensity_eq {K : Set (Unit × (M → FormSpace))}
    {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K} (h : IsSliceChart r j γ)
    {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ ball 0 r) :
    orbitDensity (Problem.coordinates k) γ s =
      |(P.frameCoordinates k (γ s).field ∘L fderiv ℝ j s).det| := by
  obtain ⟨C, hC, -⟩ := h.exists_isZeroChart
  exact congrArg (fun D => |D.det|) (Perturbation.hasFDerivAt_coordinates isOpen_ball hC
    h.isTranslate hs ((h.contDiffAt hs).differentiableAt (by simp))).fderiv

/-- **The density of the volume** does not vanish near the given solution. -/
theorem exists_det_ne_zero
    {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace (W.ofDimension P.problem x k)}
    (h : IsSliceChart r j γ) (hr : 0 < r) (hW : W.IsRegularUpTo P k)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    ∃ r' > 0, r' ≤ r ∧ ∀ s ∈ ball 0 r',
      (P.frameCoordinates k (γ s).field ∘L fderiv ℝ j s).det ≠ 0 := by
  obtain ⟨C, hC, h1⟩ := h.exists_isZeroChart
  obtain ⟨r', hr', hr'r, γ', -, h2, h3⟩ :=
    hW.exists_isOrbitChart_of_isZeroChart hM (γ 0) hC hr h1
  refine ⟨r', hr', hr'r, fun s hs => ?_⟩
  have h4 : (γ' s).field = (γ s).field :=
    congrArg Prod.snd ((h2 s hs).eq (h.isTranslate s (ball_subset_ball hr'r hs)))
  obtain ⟨L, hL⟩ := h3.velocity s hs
  have h5 := (Perturbation.hasFDerivAt_coordinates isOpen_ball hC h2 hs
    ((h.contDiffAt (ball_subset_ball hr'r hs)).differentiableAt (by simp))).unique hL
  rw [← h4]
  exact (congrArg ContinuousLinearMap.det h5).trans_ne L.toLinearEquiv.isUnit_det'.ne_zero

end IsSliceChart

end FurtherProofs.InstantonKnot
