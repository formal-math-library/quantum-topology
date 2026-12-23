/-
The parities of the operators over a cylinder are the sums of the degrees of the limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassParity
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimitSigns

/-!
# Parities of operators over a cylinder of an orbifold

## Main results

* `FurtherProofs.Orbifold.SliceDatum.hasParity_limitLines`: the parities of the operators over a
  cylinder are the sums of the degrees of the limits.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (HasParity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {B C : {B // N.term.IsCritical B}}

/-- **The parities** of the operators over a cylinder are the sums of the degrees of the limits. -/
theorem hasParity_limitLines (hN : N.term.IsRegular) {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    (B C : {B // N.term.IsCritical B}) : HasParity (N.limitLines 1 B C) (d ⟦B⟧ + d ⟦C⟧) := by
  obtain ⟨A, hA, h₁, h₂, h⟩ := N.cylinder.exists_operator_mem_limitLines (Λ := Unit) (.inr 0) B C
  obtain ⟨_, h3⟩ := ((N.cylinder.hasCylinder (.inr 0) hN).isGlueing B B C).exists
  have h4 := mem_near_of_forall hA.1 (B := B) (C := C) (R := 1)
    (fun t y ht => h₁ t y (show (1 : ℝ) * t < -1 by linarith))
      fun t y ht => h₂ t y (show 1 < (1 : ℝ) * t by linarith)
  exact h3.second.hasParity_of_mem (h ()) fun R hR hi =>
    hd (z := ((), A)) (N.cylinder.near_subset _ h4) hR hi

end SliceDatum

end FurtherProofs.Orbifold
