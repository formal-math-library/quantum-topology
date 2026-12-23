/-
Slices for the classes of solutions of a family of equations.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LimitGap

/-!
# Slices for the solutions of a family

The solutions of a family of equations with given irreducible limits and of a given dimension form a
space with slices.  The dimension is the index of the linearised problem, which does not change near
a solution.

## Main results

* `FurtherProofs.InstantonKnot.Family.isLinearization_linearization`: the linearised problem at a
  solution.
* `FurtherProofs.InstantonKnot.Family.eventually_mem_ofDimension`: the limits and the dimension
  near a solution.
* `FurtherProofs.InstantonKnot.Family.exists_isSlice`: a slice for each slice map.
* `FurtherProofs.InstantonKnot.Family.hasSlices`: the space of solutions has slices.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Family F Λ} {c : Λ → (M → FormSpace) → Φ} (hc : F.theory.IsCondition c)
include hc

/-- The linearised problem at a solution. -/
theorem isLinearization_linearization {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {z : Λ × (M → FormSpace)}
    (hz : (P.problem c).IsSolution z) :
    (P.problem c).IsLinearization z ((P.problem c).linearization z) := by
  obtain ⟨S, hS, hS'⟩ := P.exists_isSliceMap hc hz.isField (by
    rw [hz.equation_eq_zero]
    exact .zero) hC
  have h := isLinearization hz.isField hS' (hS.differentiable two_ne_zero 0)
  rwa [h.linearization_eq]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε) {x : ∀ k, (N k).CriticalClass}

/-- **The limits and the dimension do not change** near a solution. -/
theorem eventually_mem_ofDimension [FiniteDimensional ℝ Φ] {d : ℤ}
    {z : Λ × (M → FormSpace)} (hz : (P.problem c).IsSolution z)
    (hd : z ∈ W.ofDimension (P.problem c) x d) :
    ∀ᶠ v : Λ × F.imaginaryForms.jets in 𝓝 0, ∀ y, F.theory.IsTranslate z v y →
      (P.problem c).IsSolution y → y ∈ W.ofDimension (P.problem c) x d := by
  obtain ⟨B, hB⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hB' := F.imaginaryForms.isEmbedded hB
  obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap hc hz.isField (by
    rw [hz.equation_eq_zero]
    exact .zero) hB'
  have hL := isLinearization hz.isField hΨ' (hΨ.differentiable two_ne_zero 0)
  obtain ⟨⟨A₀, R, hA₀, hAz, hR⟩, L, hL', hF, hi⟩ := hd
  obtain rfl := hL.eq hL'
  have : CompleteSpace Λ := FiniteDimensional.complete ℝ Λ
  have : CompleteSpace Φ := FiniteDimensional.complete ℝ Φ
  filter_upwards [hΨ'.eventually_linearization_mem (hΨ.of_le one_le_two)
    P.isSmoothFamily_metric P.isCompact_core (fun l _ => P.metric_eq_one l) hz.isField.1.1 hB'
      (FloerAnalysis.eventually_isFredholm_index_eq hF)] with v hv y ⟨w, hw, hy⟩ hys
  have h1 := isLinearization_linearization hc hB' hys
  obtain ⟨h2, h3⟩ := hv w _ hw ((congrArg ((P.problem c).IsLinearization ·
    ((P.problem c).linearization y)) hy).mp h1)
  have h4 (p : M) : y.2 p - z.2 p = toForm (w p) :=
    (congrArg (fun q : Λ × (M → FormSpace) => q.2 p - z.2 p) hy).trans (add_sub_cancel_left _ _)
  obtain ⟨b, hb⟩ := hys.isField.2
  obtain ⟨b', hb'⟩ := hz.isField.2
  refine ⟨⟨A₀, R, hA₀, (QuaternionBundle.InClass.of_isNear ⟨?_, b + b', fun p =>
    norm_sub_le_of_le (hb p) (hb' p)⟩).trans hAz, hR⟩, _, h1, h2, h3.trans hi⟩
  simp only [h4]
  exact toForm.toContinuousLinearMap.comp_memLp' ((memLp_congr_ae hw.fst_ae_eq).1 (Lp.memLp _))


include W in
/-- **Slices near a solution with a gap**, for each map which is the equation with gauge fixing. -/
theorem exists_isSlice {K : Set (Λ × (M → FormSpace))} [(P.problem c).IsInvariant K]
    (z : (P.problem c).SolutionSpace K) {C : ℝ≥0} (hC : F.HasGap z.field C)
    (hK : ∀ᶠ v : Λ × F.imaginaryForms.jets in 𝓝 0, ∀ y,
      F.theory.IsTranslate (z.parameter, z.field) v y → (P.problem c).IsSolution y → y ∈ K)
    {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hΨ : (P.problem c).IsSliceMap (z.parameter, z.field) Ψ) (hd : ContDiff ℝ 1 Ψ) :
    ∃ U, (P.problem c).IsSlice (F.sliceSpaces P.isSmoothFamily_metric P.isCompact_core
      fun l _ hx => P.metric_eq_one l hx) F.boundedGaugeGroup
        (fun y : (P.problem c).SolutionSpace K => (y.parameter, y.field)) z Ψ U := by
  obtain ⟨Q, hQ, hD, -⟩ := P.exists_perturbation_bound
  obtain ⟨D, hD⟩ := hD z.parameter
  obtain ⟨B, hB⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hL (y : (P.problem c).SolutionSpace K) :=
    isLinearization_linearization hc (F.imaginaryForms.isEmbedded hB) y.isSolution
  exact Problem.SolutionSpace.exists_isSlice (P := P.problem c) (hG := P.isSmoothFamily_metric)
    (hK := P.isCompact_core) (h1 := fun l _ => P.metric_eq_one l) W hQ z hC hΨ hD hd hK hL

variable {W} (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hx : ∀ k B, (⟦B⟧ : (N k).CriticalClass) = x k → (N k).bundle.IsIrreducible B.1)
include hM hx

/-- **The solutions of a family** with given irreducible limits and of a given dimension form a
space with slices. -/
theorem hasSlices [FiniteDimensional ℝ Φ] {U : Set Λ} (hU : IsOpen U) (d : ℤ)
    [(P.problem c).IsInvariant {z | z ∈ W.ofDimension (P.problem c) x d ∧ z.1 ∈ U}] :
    (P.problem c).HasSlices (F.sliceSpaces P.isSmoothFamily_metric P.isCompact_core
      fun l _ hx => P.metric_eq_one l hx) {z | z ∈ W.ofDimension (P.problem c) x d ∧ z.1 ∈ U}
        F.boundedGaugeGroup fun y : (P.problem c).SolutionSpace
          {z | z ∈ W.ofDimension (P.problem c) x d ∧ z.1 ∈ U} => (y.parameter, y.field) where
  range_eq := Subtype.range_val
  exists_smul_eq_iff := Problem.SolutionSpace.exists_smul_eq_iff
  exists_isSlice z := by
    obtain ⟨B, hB⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap hc z.isSolution.isField (by
      rw [z.isSolution.equation_eq_zero]
      exact .zero) (F.imaginaryForms.isEmbedded hB)
    have h1 : Tendsto (fun v : Λ × F.imaginaryForms.jets => z.parameter + v.1) (𝓝 0)
        (𝓝 z.parameter) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨C, hC⟩ := W.exists_hasGap hM hx z.isSolution.isField.1 z.mem.1.1
    refine ⟨Ψ, exists_isSlice hc W z hC ?_ hΨ' (hΨ.of_le one_le_two)⟩
    filter_upwards [eventually_mem_ofDimension hc W z.isSolution z.mem.1,
      h1.eventually (hU.mem_nhds z.mem.2)] with v h2 h3 y hy hys
    exact ⟨h2 y hy hys, hy.fst_eq ▸ h3⟩

end FurtherProofs.InstantonKnot.Family
