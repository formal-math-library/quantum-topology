import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.Links.Proofs.KnotGroup.TorusRelator
import Canon.Published.KnotGroup.TorusAbelianization

/-!
# The abelianisation of a torus knot group

The homomorphism from the group `⟨x, y | x ^ p = y ^ q⟩` to the infinite cyclic group with
`x ↦ t ^ q` and `y ↦ t ^ p` is defined twice, as `Alexander.torusGroupHom` and as
`Published.KnotGroup.torusAbelianization`. By
`Published.Links.TorusRelator.zpowRelator_eq_relator` the two are defined on the same group.

## Main result

* `Published.Links.TorusAbelianization.torusGroupHom_eq`: the two homomorphisms are equal.
-/

namespace Published.Links.TorusAbelianization

/-- **The two homomorphisms agree**: for all integers `p` and `q`, the homomorphism
`Alexander.torusGroupHom p q` is `Published.KnotGroup.torusAbelianization p q`. -/
theorem torusGroupHom_eq (p q : ℤ) :
    Alexander.torusGroupHom p q = KnotGroup.torusAbelianization p q :=
  rfl

end Published.Links.TorusAbelianization
