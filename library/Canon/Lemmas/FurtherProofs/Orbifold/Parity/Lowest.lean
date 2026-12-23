/-
The parity of a four-orbifold with known solutions of low energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Basic

/-!
# The parity and the solutions of low energy

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLowest.parity_eq`: a solution of low energy
  tells the parity of the linearised equation.
-/

open Module
open FurtherProofs.InstantonKnot (corner_bordered isInvertible_bordered)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}

/-- **The parity of the linearised equation** for the limits of a solution of low energy. -/
theorem QuaternionBundle.Ends.HasLowest.parity_eq {c : ℝ} {X : Set (∀ k, (N k).CriticalClass)}
    (h : W.HasLowest (P.problem fun _ _ => ()) c X) {e : (∀ k, (N k).CriticalClass) → ZMod 2}
    (he : W.HasParity P e) {x : ∀ k, (N k).CriticalClass} (hx : x ∈ X) :
    e x = (finrank ℝ Λ : ZMod 2) := by
  obtain ⟨z, hz, hc⟩ := h.exists_le hx
  obtain ⟨-, -, L, hL, hi⟩ := h.of_le hz hc
  have h1 := he hz.2 ((corner_bordered L).trans
    (Family.fst_comp_eq_fieldOperator hL hz.1.isField)) (isInvertible_bordered hi)
  rw [← h1, finrank_zero_of_subsingleton (M := Unit), add_zero]

end FurtherProofs.Orbifold
