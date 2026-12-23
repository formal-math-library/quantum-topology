/-
Coherent signs of operators over a cylinder are unique.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwistedLines

/-!
# Coherent signs over a cylinder are unique

Coherent signs of the operators over a cylinder with given limits may be taken for some of the
limits alone, and they may be multiplied by one sign for each limit. There are no other ones.

## Main results, from `Signs.TwistedLines`

* `FurtherProofs.InstantonKnot.AreLineSigns.exists_isMultiple`: coherent signs are unique.
* `FurtherProofs.InstantonKnot.AreLineSigns.exists_isMultiple_carried`: isomorphisms.
-/

open Filter Manifold MeasureTheory Set UniformSpace
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.AreLineSigns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'} {𝓛 : Type*}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ τ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}

/-- The operators with these signs are glued from each other. -/
private theorem isSignedLine (hσ : AreLineSigns γ L L' hF' β σ) :
    IsSignedLine atTop (fun a : Ioi (0 : ℝ) => MetricFrame.End.laterPieces W hF' a)
      (fun s t => F.lineOperators F' γ L L' (β s) (β t)) σ :=
  ⟨fun r s t => .of_forall fun a =>
    MetricBundle.isGlueing_lineOperators hF' hσ.isInvertible a r s t, hσ.orients, hσ.multiplies⟩

end FurtherProofs.InstantonKnot.AreLineSigns
