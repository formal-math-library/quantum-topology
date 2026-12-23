/-
A cocapping operator at the waist of an oval.
-/
import Canon.KnotContact.LinkOrientation
import Canon.Lemmas.KnotContact.WaistEquation

/-!
# A cocapping operator at the waist

The equation at a negative end over the waist, framed by the values at `1`, away from the origin,
is a cocapping operator of the waist.

## Main statements

* `KnotContact.WaistCocapping.operator_spec`.
-/

noncomputable section

namespace KnotContact.WaistCocapping

open scoped ContDiff

/-- The operator with its two equations. -/
def operator : EndOperator :=
  (frame, potential, ⟨2, form 1⟩)

/-- Its end is that of a negative puncture at the waist, it is framed and reads values away from
the origin. -/
theorem operator_spec {p : Space} (hp : ∀ s, waistKnot 0 s ≠ p) :
    ∃ c : LinkChord waistKnot p, c.degree = 0 ∧ IsCocapping flowStructure c operator := by
  refine ⟨chord p, degree_chord, by rw [degree_chord]; exact zero_le_two, ?_,
    ⟨isCylindrical_flowStructure, 3, by norm_num, fun s hs => (frame_eq hp s).1 (by linarith),
      fun s hs => (frame_eq hp s).2 (by linarith), fun z hz hr v => potential_eq hz hr v⟩,
    ⟨contDiff_frame, linearIndependent_frame, contDiffOn_potential, ?_⟩,
    fun i => form_mem (fun _ => zero_ne_one) i⟩
  · show 2 = 2 - (chord p).degree
    rw [degree_chord]
  · have er : (chord p).radial flowStructure = ![0, -Complex.I, 0] := radialVector_waist
    rw [er]
    exact isFraming (by simp)

/-- The boundary condition of an operator with one end is Lagrangian if it is totally real. -/
instance {n : ℕ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {Q : Fin n → (ℂ → Vec) → ℝ} :
    CoeOut (∀ s, LinearIndependent ℂ fun i => EndOperator.frame (F, B, ⟨n, Q⟩) s (Pi.single i 1))
      (∀ s, IsLagrangianFrame (F s)) :=
  ⟨fun h s => FurtherNotions.ConormalCaps.isLagrangianFrame (h s)⟩

end KnotContact.WaistCocapping

end
