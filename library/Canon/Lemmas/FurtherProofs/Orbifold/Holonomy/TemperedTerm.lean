/-
Averages of functions of holonomies over an orbifold, for tempered families of loops.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.SystemTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Holonomy.SliceTerm
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Functions of holonomies around tempered families of loops over an orbifold

In a window of an orbifold of dimension three let a tempered family of systems of loops be given.
The averages of smooth invariant functions of the holonomies around them are smooth slice terms over
the orbifold with constants in the growth class.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.exists_sliceTerm_of_isTempered`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (LoopSystem Plane Box growthSigma)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsWindow

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] {S : InstantonKnot.MetricFrame I' N 3}
  {G : InstantonKnot.QuaternionBundle S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {e : N → X}
  {Λ : Type*} {ι : Λ → Type} [∀ α, Fintype (ι α)] [∀ α, DecidableEq (ι α)]
  {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {L : ∀ α, LoopSystem G (ι α)} {f : ∀ α, (ι α → ℍ[ℝ]) → ℝ}

/-- **Averages of invariant functions of the holonomies** around a tempered family of loops in a
window. -/
theorem exists_sliceTerm_of_isTempered (h : F.toMetricBundle.IsWindow G.toMetricBundle e)
    (hL : LoopSystem.IsTempered D L f) {ψ : Λ → Plane → ℝ} (hψ : ∀ α, ContDiff ℝ ∞ (ψ α))
    (hψc : ∀ α, HasCompactSupport (ψ α)) (hψL : ∀ α, tsupport (ψ α) ⊆ (L α).core)
    (hψD : ∃ C ∈ D, ∀ α, ∫ y, |ψ α y| ≤ C α) {κ : (Σ α, ι α) → Type} [∀ i, Fintype (κ i)]
    (hκ : (fun i => (Fintype.card (κ i) : ℝ≥0)) ∈ growthSigma D ι)
    {b : ∀ i : Σ i, κ i, Box S ((L i.1.1).loop i.1.2)} {χ : (Σ i, κ i) → ℝ × Plane → ℝ}
    (hb : LoopSystem.IsTemperedBox (growthSigma (growthSigma D ι) κ)
      (S := fun i : Σ i, κ i => L i.1.1) b χ)
    (hχ : ∀ i p, ∑ j, χ ⟨i, j⟩ p =
      GaugeAnalysis.timeCut (L i.1).width (p.1 - 2 * Real.pi) * ψ i.1 p.2) :
    ∃ P : Λ → SliceTerm F, (∀ α, (P α).IsSmoothTerm ∧
      DependsOn (P α).majorant.toFun (e '' (L α).tori) ∧
        ∀ A, (P α).function A = ∫ y, ψ α y * f α ((L α).holonomy (A ∘ e) y)) ∧
      ∀ m, ∃ C ∈ D, ∀ α, (P α).IsBound m (C α) := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  by_contra hG
  obtain ⟨P, h1, h2⟩ := hL.exists_sliceTerm hψ hψc hψL hψD hκ hb hχ
  have h3 (α : Λ) := (L α).isCompact_tori
  exact hG ⟨fun α => h.extendTerm (P α) (h3 α) (h1 α).2.1, fun α =>
    ⟨h.isSmoothTerm_extendField (h1 α).1 (h3 α) (h1 α).2.1,
      h.dependsOn_extendField (h3 α) (h1 α).2.1, fun A => (h1 α).2.2 _⟩, fun m =>
    let ⟨C, hC, hP⟩ := h2 m
    ⟨C, hC, fun α => h.isBound_extendField (h1 α).1 (hP α) (h3 α) (h1 α).2.1⟩⟩

end FurtherProofs.Orbifold.MetricBundle.IsWindow
