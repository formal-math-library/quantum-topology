/-
The entries of the words in the arrows of a quiver.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.StrandRing
import Canon.QuantumGroup.QuantumQuiver.Localization

/-!
# The entries of a word in the arrows

* `FurtherProofs.QuiverAzumaya.wordEntry`: an entry of the product of the matrices of a word in
  the arrows of the doubled quiver.
-/

noncomputable section

open Matrix QuantumGroup SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- An entry of the product of the matrices of a word in the arrows; it is zero for a word that is
not a path between the two basis vectors. -/
def wordEntry (q : ℂˣ) (x y : Σ v, Fin (d v)) (p : List (Q.I₁ ⊕ Q.I₁)) :
    DetLocalizedQuantumQuiverAlgebra q Q d :=
  (p.map fun a => block (DetLocalizedQuantumQuiverAlgebra.gen q Q d a)).prod x y

end FurtherProofs.QuiverAzumaya

end
