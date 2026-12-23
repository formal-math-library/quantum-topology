import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TorusBraidWord
import Canon.Published3.Braid.TorusBraidWord

/-!
# The word of a torus braid

The proofs on torus knots write the braid `(σ₁ σ₂ ⋯ σ_n) ^ q` on `n + 1` strands as the word
`Canon.TorusKnotJones.torusWord n q`, which is the official word
`Published3.torusBraidWord (n + 1) q`.
-/

namespace Published3.Links

/-- **The words of a torus braid agree.** -/
theorem torusWord_eq_torusBraidWord (n q : ℕ) :
    Canon.TorusKnotJones.torusWord n q = torusBraidWord (n + 1) q := by
  rw [Canon.TorusKnotJones.torusWord, torusBraidWord, List.ofFn_eq_map]

end Published3.Links
