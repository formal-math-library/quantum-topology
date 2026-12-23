import Canon.Lemmas.KLR.OneBlackLastRed
import Canon.Lemmas.KLR.RedStrandAddition

/-!
# A red strand added to diagrams with one black strand

With one black strand with label `i`, a Stendhal triple is `KLR.StendhalTriple.onePos lam i p`,
where `p` counts the red strands on the left of the black strand. Adding a red strand on the
right of all strands keeps this number.
-/

universe u

namespace KLR

namespace StendhalTriple

variable {I : Type u} {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (i : I)

/-- Adding a red strand on the right of a diagram with one black strand keeps the number of red
strands on the left of the black strand. -/
theorem addRed_onePos {p : ℕ} (hp : p ≤ l) :
    (onePos (Fin.init lam) i p).addRed lam = onePos lam i p :=
  eq_onePos_of_kappa_castSucc hp (addRed_kappa_castSucc lam _) (addRed_kappa_last lam _)

end StendhalTriple

end KLR
