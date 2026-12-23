import Canon.Lemmas.Matrix.Bareiss
import Canon.Published3.LinearAlgebra.BareissRound

/-!
# Rounds of fraction-free elimination on arrays

The proofs run Bareiss's elimination over a field on arrays indexed by pairs of natural numbers,
from which the matrices are cut out.  A round `Bareiss.step` does to each of these matrices what
`Published3.bareissRound` does.
-/

namespace Published3.Links

variable {K : Type*} [Field K] (d : K) (A : ℕ → ℕ → K)

/-- The first `m` rows and `n` columns of the array after a round are the round of the first `m + 1`
rows and `n + 1` columns of the array before. -/
theorem bareissStep_snd (m n : ℕ) :
    Matrix.of (fun (i : Fin m) (j : Fin n) => (Bareiss.step (d, A)).2 i j) =
      bareissRound d (Matrix.of fun i j => A i j) :=
  rfl

/-- The pivot that a round leaves for the next one is the corner entry of the array before it. -/
theorem bareissStep_fst : (Bareiss.step (d, A)).1 = A 0 0 :=
  rfl

end Published3.Links
