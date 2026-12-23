/-
Degrees modulo two of the critical classes of a slice which is an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Degree
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LimitParity

/-!
# Degrees modulo two

Over the cylinder of a slice with regular critical connections the parity of the linearised equation
is the sum of two degrees, one for each limit.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_hasParity_cylinder`: **degrees modulo two**.
-/

namespace FurtherProofs.Orbifold.SliceDatum

/-- **Degrees modulo two** of the critical classes, whose sums are the parities of the linearised
equations over the cylinder. -/
theorem exists_hasParity_cylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} (hN : N.term.IsRegular) :
    ∃ d : N.CriticalClass → ZMod 2,
      N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)) := by
  obtain ⟨δ, hδ⟩ := N.exists_isIndexDegree hN N.hasIndexStep (by norm_num)
  refine ⟨δ, ?_⟩
  refine N.cylinder.hasParity_of_index (fun k => ?_) (N.isAdapted_family Unit)
    (fun _ _ => .one) fun x A R C hA hb hC h => ?_
  · rcases k with k | k <;> exact hN
  · rw [← CharTwo.sub_eq_add]
    refine hδ hA hb hC (R := R) fun k => ?_
    rcases k with k | k <;> obtain rfl := Subsingleton.elim 0 k
    · exact h (.inl 0)
    · exact h (.inr 0)

end FurtherProofs.Orbifold.SliceDatum
