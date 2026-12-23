/-
Sections over manifolds which are identified.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.WholeIdentification

/-!
# Manifolds which are identified

If two manifolds with bundles are identified, then sections are carried along.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.isCarriedAlong`: the isomorphisms of
  sections.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M}

/-- **Sections are carried along** an identification of two manifolds. -/
theorem MetricBundle.IsIdentification.isCarriedAlong (h : F'.IsIdentification F j)
    (hs : j.source = univ) (ht : j.target = univ) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] : IsCarriedAlong (h.jetEquiv hs ht).toContinuousLinearEquiv
      (h.toIsIdentification.lpEquiv W hs ht).toContinuousLinearEquiv j (fun _ => .id ℝ V)
        fun _ => .id ℝ W where
  tendsto_ae p hp := (h.toIsIdentification.ae_comp hp).mono fun x hx => hx (hs ▸ mem_univ x)
  jetValue_eq u := by
    have h1 := h.toIsIdentification.coeFn_lpEquiv hs ht (F.jetValue u)
    rw [← h.jetValue_jetEquiv hs ht u] at h1
    exact h1
  apply_eq f := h.toIsIdentification.coeFn_lpEquiv hs ht f

end FurtherProofs.InstantonKnot
