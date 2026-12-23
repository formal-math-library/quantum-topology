/-
A reduced admissible Montesinos diagram that is not twist reduced.
-/
import Canon.Diagram.MontesinosDiagram
import Canon.Diagram.TwistReduced
import Canon.Lemmas.Diagram.Iso

/-!
# A reduced admissible Montesinos diagram that is not twist reduced

If two slopes are above `1`, the outer horizontal bands of two tangles may bound the same regions
although other crossings lie between them.
-/

namespace FurtherTheory

open Diagram

/-- A reduced admissible Montesinos diagram with two slopes above `1` need not be twist reduced: in
a diagram with slopes `5/2`, `5/2`, `1/2` the two horizontal crossings at the right of the first
tangle are twist equivalent to those of the second one, and other crossings lie between them. -/
theorem exists_isAdmissibleMontesinos_not_isTwistReduced :
    ∃ P, IsAdmissibleMontesinos P [5 / 2, 5 / 2, 1 / 2] ∧ ¬ IsTwistReduced P := by
  have h5 : IsConstantSign (5 / 2) [(2, true), (2, true)] :=
    ⟨by simp, by norm_num, by norm_num [fraction]⟩
  have h1 : IsConstantSign (1 / 2) [(0, true), (2, true)] :=
    ⟨by simp, by norm_num, by norm_num [fraction]⟩
  have h5' : |(5 / 2 : ℚ)| < 1 → HasAdmissibleSides (decide ((0 : ℚ) < 5 / 2)) true
      [(2, true), (2, true)] := fun h => absurd h (by norm_num [abs_of_pos])
  let P : PD := numerator (([[(2, true), (2, true)], [(2, true), (2, true)],
    [(0, true), (2, true)]].map (bandTangle true)).foldr tangleSum zeroTangle)
  refine ⟨P, ⟨⟨by simp, by decide +kernel, by decide +kernel, _,
    .cons h5 (.cons h5 (.cons h1 .nil)), PD.Iso.refl _⟩, _,
    .cons ⟨h5, h5'⟩ (.cons ⟨h5, h5'⟩ (.cons ⟨h1, fun _ => by simp [HasAdmissibleSides]⟩ .nil)),
    PD.Iso.refl _⟩, fun h => ?_⟩
  -- the crossings of the first tangle of slope `5/2` are no union of twist regions
  have h₁ := (h (⟨2, by decide +kernel⟩ : P.Crossing) ⟨6, by decide +kernel⟩).1 (by decide +kernel)
  have h₂ : ∀ c c' : P.Crossing, P.BoundBigon c c' → (c.val < 4 ↔ c'.val < 4) := by decide +kernel
  simpa using (Equivalence.eqvGen_iff (r := fun c c' : P.Crossing => c.val < 4 ↔ c'.val < 4)
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩).1 (h₁.mono h₂)

end FurtherTheory
