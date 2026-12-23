import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.OrientedBoundary

/-!
# Oriented boundaries: disjoint unions and segments

Facts about `Manifold.Orientation.IsBoundary` that are used to test oriented cobordisms.

## Main results

* `FurtherProofs.DInvariant.Manifold.Orientation.IsBoundary.comp_sumSwap`: exchanging the two
  summands of a disjoint union that is an oriented boundary. -/

open scoped Manifold ContDiff

open Module Set

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

namespace Orientation

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H' W] [IsManifold J 1 W]

/-- If the disjoint union `M ⊕ M'` is the oriented boundary of `W` by `j`, then the disjoint
union `M' ⊕ M`, with the summands exchanged, is the oriented boundary of `W` by `j` composed
with the exchange. -/
theorem IsBoundary.comp_sumSwap {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'} {j : M ⊕ M'
        → W}
    {oW : Manifold.Orientation J W} (h : (o.sum o').IsBoundary j oW) :
    (o'.sum o).IsBoundary (j ∘ Sum.swap) oW := by
  obtain ⟨hj, hemb, hr, hinj, hd, hor⟩ := h
  have hl : ∀ x : M', mfderiv I J (j ∘ Sum.swap) (Sum.inl x) = mfderiv I J j (Sum.inr x) :=
    fun x => by
      rw [← mfderiv_comp_inl, ← mfderiv_comp_inr]
      rfl
  have hr' : ∀ x : M, mfderiv I J (j ∘ Sum.swap) (Sum.inr x) = mfderiv I J j (Sum.inl x) :=
    fun x => by
      rw [← mfderiv_comp_inr, ← mfderiv_comp_inl]
      rfl
  refine ⟨hj.comp ContMDiff.swap, hemb.comp (Homeomorph.sumComm M' M).isEmbedding, ?_, ?_, hd, ?_⟩
  · rw [Sum.swap_leftInverse.surjective.range_comp]
    exact hr
  · rintro (x | x)
    · rw [hl]
      exact hinj (Sum.inr x)
    · rw [hr']
      exact hinj (Sum.inl x)
  · rintro (x | x) b c hc0 hci
    · exact hor (Sum.inr x) b c hc0 fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hl x))
    · exact hor (Sum.inl x) b c hc0 fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] E' => L (b i)) (hr' x))

end Sum

end Orientation

end FurtherProofs.DInvariant.Manifold
