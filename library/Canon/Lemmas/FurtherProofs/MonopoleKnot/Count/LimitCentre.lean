/-
Fields with limits are centres of slices.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying

/-!
# Fields with limits

A field on a four-manifold with cylindrical ends which tends exponentially to monopoles on the
slices is bounded with all derivatives, and it is near a field which is constant far out.  So the
equations of a family are smooth near it.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.IsAsymptotic.isCentre`.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {κ : Type*} [Finite κ]

/-- **Fields which tend to generators** at the ends are centres. -/
theorem SpincBundle.IsAsymptotic.isCentre {e : κ → S.End} {u : M → PairSpace}
    {x : ∀ k, MonopoleFloer.Field (e k).datum.Slice} (hu : SpincBundle.IsAsymptotic e u x)
    {τ : M → ℝ} (he : IsEndSystem τ fun k => (e k).toMetricEnd) {P : S.Family Λ} (hP : P.HasEnds e)
    (hx : ∀ k, (e k).datum.IsGenerator (x k)) : P.IsCentre u := by
  choose a ha using fun k => (hx k).exists_isRepresentedBy
  obtain ⟨v, R, hv, hvx⟩ := exists_isSmooth_eq he fun k => (hx k).smooth
  refine ⟨hu.1, exists_orderSize_le_of_isAsymptotic he hu.1 (fun k => (hx k).smooth) hu.2, v, hv,
    hP.isConstantFarOut fun k => ⟨x k, ha k, hvx k⟩,
    exists_isSecondJet_of_isAsymptotic (w := u - v) he (hu.1.sub hv) fun k => ?_⟩
  obtain ⟨_, δ, hδ, h⟩ := hu.2 k
  exact ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := v) (by rwa [add_sub_cancel]) (hvx k)⟩

end FurtherProofs.MonopoleKnot
