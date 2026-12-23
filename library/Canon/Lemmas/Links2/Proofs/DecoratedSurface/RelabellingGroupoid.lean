import Canon.Lemmas.Links2.Proofs.DecoratedSurface.Relabelling
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelSum
import Canon.Published2.DecoratedSurface.DiffeoOperations

/-!
# Inverses and composites of diffeomorphisms of decorated surfaces

The relabellings of the proofs are the official diffeomorphisms of decorated surfaces. Their
inverses and composites are the official ones.

## Main results

* `Published2.Links.DecoratedSurface.relabellingEquiv_symm`: inverses.
* `Published2.Links.DecoratedSurface.relabellingEquiv_trans`: composites.
-/

namespace Published2.Links.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S T U : Canon.DecoratedSurface r}

/-- **Inverses agree** for all relabellings. -/
theorem relabellingEquiv_symm (L : S.Relabelling T) :
    relabellingEquiv T S L.symm = (relabellingEquiv S T L).symm :=
  rfl

/-- **Composites agree** for all relabellings. -/
theorem relabellingEquiv_trans (L : S.Relabelling T) (L' : T.Relabelling U) :
    relabellingEquiv S U (L.trans L') = (relabellingEquiv S T L).trans (relabellingEquiv T U L') :=
  rfl

end Published2.Links.DecoratedSurface
