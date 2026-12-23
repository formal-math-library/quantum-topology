import Canon.Lemmas.StandardForms.Torres.Unitary
import Canon.Published2.ColouredBurau.IntersectionForm

/-!
# Two conventions for the intersection form of a punctured disc

The intersection form of a disc with coloured punctures counts the punctures from the left.  The
form in the proof of the Torres formula is the same form with the punctures counted from the right
and the two arguments exchanged.
-/

namespace Published2.Links.ColouredBurau

open Published2.ColouredBurau StandardForms.Torres

variable {R : Type*} [CommRing R] {m : ℕ}

/-- **The two intersection forms agree** for all colours of the punctures, when the punctures are
counted in the opposite order and the two arguments change places. -/
theorem intersectionForm_eq_colForm (c : Fin m → Rˣ) :
    intersectionForm c = ((colForm (c ∘ Fin.rev)).submatrix Fin.rev Fin.rev).transpose := by
  ext i j
  simp only [intersectionForm, colForm, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.of_apply, Function.comp_apply, Fin.rev_rev, Fin.rev_lt_rev, Fin.rev_inj]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp only [h, h.not_gt, h.ne', if_true, if_false]
    ring

end Published2.Links.ColouredBurau
