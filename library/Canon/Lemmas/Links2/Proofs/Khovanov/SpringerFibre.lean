import Canon.Lemmas.Khovanov.SpringerFibre.Bridge

/-!
# The flags lowered by a shift and the Springer fibre

The homeomorphism of the `(n, n)` Springer fibre with a union of tori is proved for a model: the
shift `Khovanov.SpringerFibre.lower n` of two strings of `n` orthonormal vectors, and the finite
flags `Khovanov.SpringerFibre.StepFlag n` that the shift lowers by one step. The shift is the
standard nilpotent operator with two Jordan blocks of size `n`, and the flags are, with their
topology, the points of its Springer fibre.

## Main results

* `Published2.Links.SpringerFibre.lower_eq_twoBlockNilpotent`: the two operators are equal.
* `Published2.Links.SpringerFibre.stepFlagHomeomorph`: the two spaces of flags are homeomorphic,
  each flag corresponding to the flag with the same members.
-/

noncomputable section

open Khovanov Khovanov.SpringerFibre

namespace Published2.Links.SpringerFibre

/-- The shift that lowers two strings of `n` orthonormal vectors is the standard nilpotent operator
with two Jordan blocks of size `n`, for every `n`. -/
theorem lower_eq_twoBlockNilpotent (n : ℕ) : lower n = twoBlockNilpotent n :=
  (twoBlockNilpotent_eq_lower n).symm

/-- The space of the flags lowered by a step by the shift is the Springer fibre of the standard
nilpotent operator with two Jordan blocks of size `n`, for every `n`. -/
def stepFlagHomeomorph (n : ℕ) : StepFlag n ≃ₜ Khovanov.SpringerFibre (twoBlockNilpotent n) :=
  (homeomorphStepFlag n).symm

/-- Corresponding flags have the same members. -/
@[simp]
theorem space_stepFlagHomeomorph {n : ℕ} (F : StepFlag n) (i : Fin (2 * n + 1)) :
    SpringerFlag.space (stepFlagHomeomorph n F) i = F.space i := by
  obtain ⟨V, rfl⟩ := (homeomorphStepFlag n).surjective F
  rw [stepFlagHomeomorph, Homeomorph.symm_apply_apply]
  rfl

/-- A point of the Springer fibre corresponds to the flag of its members up to the dimension. -/
@[simp]
theorem space_stepFlagHomeomorph_symm {n : ℕ}
    (V : Khovanov.SpringerFibre (twoBlockNilpotent n)) (i : Fin (2 * n + 1)) :
    ((stepFlagHomeomorph n).symm V).space i = SpringerFlag.space V i := rfl

end Published2.Links.SpringerFibre
