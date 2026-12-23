/-
The circles of a band pair are small isotopic translates of each other.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.Links2.Proofs.SmallTranslate.Range
import Canon.Lemmas.Links2.SmallTranslate.SineGraph

/-!
# Band pairs

In a band pair the two families of circles of a Heegaard diagram are the cores of disjoint bands and
the graphs of a sine in them.  So the circles of the second family are small isotopic translates of
those of the first one, off the basepoints.

## Main results

* `Published2.Links.SmallTranslate.areSmallTranslates_of_isBandPair`: the two families.
-/

open Set FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer

namespace Published2.Links.SmallTranslate

/-- **Band pairs are small translates.**  When the two families of circles of a Heegaard diagram
are a band pair, the upper circles are small isotopic translates of the lower ones off the
basepoints. -/
theorem areSmallTranslates_of_isBandPair {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (h : IsBandPair D G) : AreSmallTranslates (range D.w) D.lower D.upper := by
  intro i
  have hG := h.bands.isBand i
  refine (isSmallTranslate_mul_sine hG (c := 1 / 4) (by norm_num) (by norm_num)
    fun p hp => ?_).of_range_eq (D.lower_isSmoothEmbedding i) (D.upper_isSmoothEmbedding i)
      ?_ ?_
  · simp only [mem_union, mem_iUnion, h.lower, h.upper, not_or, not_exists]
    refine ⟨h.bands.notMem i p hp, fun j hj => ⟨?_, ?_⟩⟩
    · rintro ⟨u, hu⟩
      exact hj (h.bands.eq_of_apply_eq j i _ _ (by simp) hp hu)
    · rintro ⟨u, hu⟩
      exact hj (h.bands.eq_of_apply_eq j i _ _ ((abs_lensHeight_lt u).trans (by norm_num)) hp hu)
  · rw [h.lower, Surgery.range_graphCircle (hG.periodic_graph fun _ => rfl)]
    rfl
  · rw [h.upper, Surgery.range_graphCircle (hG.periodic_graph fun s => by
      simp [Real.sin_add_two_pi])]
    simp only [lensHeight, one_div, inv_mul_eq_div]

end Published2.Links.SmallTranslate
