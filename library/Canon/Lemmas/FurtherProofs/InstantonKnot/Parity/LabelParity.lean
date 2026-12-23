/-
The degrees of all limits of operators over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EitherSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GlueingDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitClasses

/-!
# The degrees of complex linear limits

Let critical connections have degrees modulo two, whose sums are the parities of the operators over
the cylinder.  Then all limits have such degrees.  Those of complex linear limits are equal.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.exists_labelDegree`: **degrees of complex linear
  limits**.
-/

namespace FurtherProofs.InstantonKnot

/-- **Degrees of complex linear limits**: the parities of the operators over the cylinder are the
sums of the degrees of their limits. -/
theorem SliceDatum.exists_labelDegree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} (hN : N.term.IsRegular)
    (v : N.UnitForm) {d₀ : N.CriticalClass → ZMod 2}
    (hd₀ : ∀ B C, HasParity (N.limitLines 1 B C) (d₀ ⟦B⟧ + d₀ ⟦C⟧)) :
    ∃ d : Label v → ZMod 2, (∀ B, d (.inl B) = d₀ ⟦B⟧) ∧
      (∀ β β' : ComplexTerm v, d (.inr β) = d (.inr β')) ∧
        ∀ s t : Label v, HasParity (N.lines 1 s.term t.term) (d s + d t) :=
  exists_degree_of_isGlueing (𝒟 := fun s t : Label v => N.lines 1 s.term t.term)
    (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0) hd₀ fun _ _ =>
      hasParity_of_isAlmostComplex v.jetStructure_comp_self v.lpStructure_comp_self
        fun _ => isAlmostComplex_of_mem_lines_one

end FurtherProofs.InstantonKnot
