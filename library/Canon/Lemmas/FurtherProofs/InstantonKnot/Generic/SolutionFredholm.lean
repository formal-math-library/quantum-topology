/-
The linearised problem of a family of metrics and perturbations is a Fredholm operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.FredholmSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FixedParameters

/-!
# The linearised problem at solutions

At a solution with non-degenerate limits the linearised problem of a family of metrics and
perturbations is a Fredholm operator, whatever the metric for the parameter of the solution.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_ends`: the ends for the metric of one parameter.
* `FurtherProofs.InstantonKnot.Family.isFredholm_linearization`: the linearised problem.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Family F Λ}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ} {l : Λ}
  {A : M → FormSpace} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- **The ends for the metric of one parameter.** -/
theorem exists_ends (hW : P.IsAdapted W) (l : Λ) : ∃ W' : (F.stretch (P.metric l)).Ends N ε,
    (P.rebase l).IsAdapted W' ∧ ∀ A x, F.IsConnection A →
      ((P.metric l).components A ∈ W'.withLimits x ↔ A ∈ W.withLimits x) := by
  obtain ⟨R, hR⟩ := P.isCompact_core.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
  have h1 (x : M) (hx : max R 0 < W.time x) : (P.metric l).toFun x = 1 :=
    P.metric_eq_one l fun h => (hR ⟨x, h, rfl⟩).not_gt ((le_max_left _ _).trans_lt hx)
  obtain ⟨r, hr⟩ := hW
  exact ⟨W.stretch (le_max_right R 0) h1,
    ⟨_, fun k => W.isSliceTermAfter_stretch _ h1 (hr k)⟩,
    fun A x hA => W.mem_withLimits_stretch _ h1 hA x⟩

variable [J.Boundaryless] [Finite κ]

/-- **The linearised problem is a Fredholm operator** at solutions with non-degenerate limits. -/
theorem isFredholm_linearization [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    (hW : P.IsAdapted W) (hN : ∀ k, (N k).term.IsRegular) {c : Λ → (M → FormSpace) → Φ}
    (hc : F.theory.IsCondition c) {x : ∀ k, (N k).CriticalClass} (hA : A ∈ W.withLimits x)
    (hz : (P.problem c).IsSolution (l, A)) (hL : (P.problem c).IsLinearization (l, A) L) :
    L.IsFredholm := by
  obtain ⟨e, i, L', -, hL', hz', hL''⟩ := P.exists_rebase hz hL
  obtain ⟨W', hW', h1⟩ := exists_ends hW l
  obtain ⟨A₀, r, hA₀, hAA₀, h2⟩ := (h1 A x hz.isField.1).2 hA
  obtain ⟨S, hS⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨L₁, hL₁, h3, -⟩ := W'.hasDimension hW' hN hA₀ h2 (W'.exists_norm_le hA₀ h2)
    ((F.stretch (P.metric l)).imaginaryForms.isEmbedded hS) hz'.isField hAA₀
      (fun x => (P.rebase_metric_self l x).symm ▸ .one)
        (hc.stretch P.isCompact_core fun _ => P.metric_eq_one l) ⟨L', hL''⟩
  rw [hL₁.eq hL''] at h3
  refine (ContinuousLinearMap.ext fun y => ?_ : _ = L) ▸ (FloerAnalysis.isFredholm_equiv_comp h3
    ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr e) (i.prodCongr (.refl ℝ Φ)).symm).1
  show (i.symm (L' (y.1, e y.2)).1, (L' (y.1, e y.2)).2) = L y
  rw [hL', i.symm_apply_apply]

end Family

end FurtherProofs.InstantonKnot
