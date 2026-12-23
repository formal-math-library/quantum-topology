/-
The Euler classes of the tangent lines at the marks.
-/
import Canon.Lemmas.GromovWitten.Tangent.CoordinateField
import Canon.Lemmas.GromovWitten.Tangent.ForgetCoordinate

/-!
# The Euler classes of the tangent lines

## Main results

* `GromovWitten.eulerPolynomial_tangentBundle`: the Euler class of the tangent lines at a mark.
-/

open Polynomial
open FurtherTheory.DeligneMumford (psi)

noncomputable section

namespace GromovWitten

/-- **The Euler class of the tangent lines at the mark `i`** is `X - ψ_i`. -/
theorem eulerPolynomial_tangentBundle {g m : ℕ} (hg : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) :
    (tangentBundle (g := g) i).eulerPolynomial (fun _ => one_pos) hg = X - C (psi i) :=
  have ⟨_, _, hζ⟩ := exists_isCoordinateField hg i
  have ⟨_, _, h⟩ := hζ.exists_isTangentCoordinate hg
  h.eulerPolynomial_tangentBundle hg

end GromovWitten
