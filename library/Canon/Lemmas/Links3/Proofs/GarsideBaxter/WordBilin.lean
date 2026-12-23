import Canon.Lemmas.GarsideBaxter.NonCrossing.Lattice
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.PositiveSystem

/-!
# The Euler form of a word as a bilinear map

The proofs on non-crossing partitions attach a bilinear map to every matrix and every word. For the
matrix of a Coxeter group and a word that contains each letter once it is the official Euler form
with its arguments exchanged.
-/

namespace Published3.Links.PositiveSystem

/-- **The Euler form.** The bilinear map of a word that contains each letter once is the official
Euler form with its arguments exchanged. -/
theorem wordBilin_eq {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {l : List B}
    (hl : l.Nodup) (hmem : ∀ b, b ∈ l) :
    GarsideBaxter.NonCrossing.wordBilin M.geometricCartanMatrix l = (Coxeter.eulerForm M l).flip :=
  LinearMap.ext₂ fun x y => wordForm_eq hl hmem x y

end Published3.Links.PositiveSystem
