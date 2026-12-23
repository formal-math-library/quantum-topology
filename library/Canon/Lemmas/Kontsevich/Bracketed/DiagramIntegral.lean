import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Writhe
import Canon.Lemmas.Kontsevich.Bracketed.StrandIntegral
import Canon.Tangle.Isotopy

/-!
# Diagrams of string links with bracketed ends

The Kontsevich integral of a framed string link with brackets on its end points is computed from
any of its diagrams, as `FurtherNotions.BracketedIntegral.diagramIntegral`.

## Main definitions

* `FurtherNotions.BracketedIntegral.IsStringLinkDiagram b T w D`: the q-tangle diagram `D` is one of the
  string link `T` with the framing numbers `w` and the brackets `b`.
-/

open FiniteTypeFoundations Kontsevich

namespace FurtherNotions.BracketedIntegral

/-- `D` is a diagram of the string link `T` with the framing numbers `w` and with the brackets `b`
on the end points, at the top as at the bottom: a tangle that is isotopic to `T` with fixed end
points, with the same numbering of the strings, has the picture `D`, and the string `i` crosses
itself `w i` times in `D`, counted with signs. -/
def IsStringLinkDiagram {m : ℕ} (b : NonAssocWord Unit) (T : TangleB m 0) (w : Fin m → ℤ)
    (D : QTangleDecomposition (Fin m)) : Prop :=
  Level.unsigned D.top = b ∧ Level.unsigned D.bottom = b ∧ (∀ i, D.writhe i i = w i) ∧
    ∃ S : TangleB m 0, T.FixedEndIsotopic S ∧ (∀ i, S.arc i 0 = T.arc i 0) ∧
      D.Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm S

end FurtherNotions.BracketedIntegral
