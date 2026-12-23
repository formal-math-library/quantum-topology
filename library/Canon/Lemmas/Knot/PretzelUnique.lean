import Canon.Knot.Pretzel
import Canon.Lemmas.Knot.DiagramUnique

/-!
# The pretzel knot of a list is one knot up to its direction

## Main results

* `Knot.isPretzel_iff_isotopicB_or_reverse`
-/

open scoped Manifold

namespace Knot

variable {q : List ℤ} {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The knots `P(q₁, …, qₙ)` are one isotopy class up to reversal**: besides one such knot these
are the knots that are isotopic to it or to its reverse. -/
theorem isPretzel_iff_isotopicB_or_reverse (h : IsPretzel q K) :
    IsPretzel q K' ↔ K'.IsotopicB K ∨ K'.IsotopicB K.reverse := by
  obtain ⟨o, ho⟩ := h
  refine ⟨fun ⟨o', ho'⟩ => ho'.isotopicB_or_reverse ho, ?_⟩
  rintro (h | h)
  · exact ⟨o, ho.of_isotopic h.symm⟩
  · obtain ⟨o', ho'⟩ := o.exists_reverse
    exact ⟨o', (ho.reverse ho').of_isotopic h.symm⟩

end Knot
