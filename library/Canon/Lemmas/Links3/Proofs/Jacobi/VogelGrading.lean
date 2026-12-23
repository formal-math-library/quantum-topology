/-
The grading of Vogel's algebra, in both descriptions.
-/
import Canon.Lemmas.Jacobi.VogelDegree
import Canon.Published3.Jacobi.VogelGrading

/-!
# The grading of Vogel's algebra

`Jacobi.Space.connTrivalentPart` counts the trivalent vertices of the connected diagrams, and the
official `Published3.Jacobi.connDegreePart` all their vertices, the legs among them. On Vogel's
algebra both give the same grading.

## Main results

* `Published3.Links.VogelGrading.degreePart_eq`
-/

namespace Published3.Links.VogelGrading

open Published3.Jacobi

/-- Connected diagrams with `d` trivalent vertices are those whose degree is half of the number `d`
and the number of legs together. -/
theorem connTrivalentPart_eq (R : Type*) [CommRing R] (L : Type*) [DecidableEq L] {d n : ℕ}
    (h : d + Nat.card L = 2 * n) :
    _root_.Jacobi.Space.connTrivalentPart R L d = connDegreePart R L n := by
  refine congrArg (Submodule.span R) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨D, hD, rfl⟩
    exact ⟨d, D, hD, h, rfl⟩
  · rintro ⟨m, D, hD, hm, rfl⟩
    obtain rfl : m = d := by omega
    exact ⟨D, hD, rfl⟩

/-- **The grading of Vogel's algebra** is the official one. -/
theorem degreePart_eq (d : ℕ) : _root_.Jacobi.Lambda.degreePart d = lambdaDegreePart d := by
  rw [_root_.Jacobi.Lambda.degreePart, lambdaDegreePart,
    connTrivalentPart_eq ℚ (Fin 3) (n := d + 2) (by rw [Nat.card_fin]; ring)]

end Published3.Links.VogelGrading
