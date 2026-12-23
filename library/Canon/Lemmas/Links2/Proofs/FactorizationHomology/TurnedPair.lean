import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CentreSpin
import Canon.Published2.DiscEmbeddings.Rotation

/-!
# Embeddings of two planes turned about the origins

The circle acts on the embeddings of planes in planes by conjugation with rotations.  The proofs use
this action for two planes in one.

## Main result

* `Published2.Links.FactorizationHomology.turnedPair_eq_rotate`
-/

open FactorizationHomology.Disk2Op FactorizationHomology.Bridge.CentreSpin

namespace Published2.Links.FactorizationHomology

/-- **The actions of the circle agree.**  For every angle `θ` and every embedding of two planes in
one, the embedding turned by `θ` in the proofs is the official rotation by `θ`. -/
theorem turnedPair_eq_rotate (θ : ℝ) (f : PlanesEmbedding 2 1) :
    turnedPair θ f = DiscEmbeddings.rotate θ f :=
  rfl

end Published2.Links.FactorizationHomology
