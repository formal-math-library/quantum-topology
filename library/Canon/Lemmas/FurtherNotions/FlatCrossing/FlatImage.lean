/-
The image of a flat framed link.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Canon.Lemmas.Skein.Embedding

/-!
# Images of flat framed links

An embedding of a manifold, which preserves given orientations, carries a framed link that is flat
in tubes to one that is flat in the images of the tubes.

## Main results

* `FurtherNotions.FlatCrossing.isFlat_image`
-/

open Function Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'} {ι : Type*} {D D' : Set ℂ} {e : ι → ℂ × ℝ → M}
  {e' : ι → ℂ × ℝ → M'} {a m r : ℝ} {N : ι → ℕ}

/-- A framed link that is flat in tubes is flat in larger tubes of a larger manifold, if it misses
the other vertical lines of these. -/
theorem isFlat_image {f : M → M'} (hf : ContMDiff I I' ∞ f) (hfi : Injective f)
    (hfo : o.Preserves o' f) {J : FramedLink I M} (hJ : IsFlat D e a m r N J)
    (he : ∀ i, ∀ v ∈ D, ∀ z, f (e i (v, z)) = e' i (v, z))
    (hD : ∀ i k, ∀ t ∈ Icc (-1 : ℝ) 1, ((m + r * cableStrand (N i) k t : ℝ) : ℂ) ∈ D)
    {J' : FramedLink I' M'} (hJ' : (J' : Set M') = f '' J)
    (hD' : ∀ i, ∀ v ∈ D' \ D, ∀ z, e' i (v, z) ∉ J') : IsFlat D' e' a m r N J' := by
  obtain ⟨n, b, hb, hJb, h⟩ := hJ.exists_bands
  refine ⟨fun i v hv' z hz => ?_, n, _, hb.comp_of_preserves hf hfi hfo, ?_, fun i k => ?_⟩
  · by_cases hv : v ∈ D
    · rw [← hJ.mem_iff i v hv z hz, ← he i v hv z, hJ']
      exact hfi.mem_set_image
    · refine iff_of_false (hD' i v ⟨hv', hv⟩ z) ?_
      rintro ⟨k, t, ht, rfl⟩
      exact hv (hD i k t ht)
  · rw [hJ', hJb]
    exact (bandSet_comp f b).symm
  · obtain ⟨j, τ, κ, σ, h1, h2, h3⟩ := h i k
    exact ⟨j, τ, κ, σ, h1, h2, fun z hz t ht => by rw [h3 z hz t ht, he i _ (hD i k t ht)]⟩

end FurtherNotions.FlatCrossing
