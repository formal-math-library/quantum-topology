/-
Isomorphic triples of enhanced knot contact homology.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Official

/-!
# Isomorphic triples

Isomorphism of the triples of enhanced knot contact homology is symmetric and transitive.

## Main results

* `KnotContact.LinkChoices.IsomorphicFixingTorus.symm`
* `KnotContact.LinkChoices.IsomorphicFixingTorus.trans`
-/

namespace KnotContact.LinkChoices.IsomorphicFixingTorus

variable {K K' K'' : SpaceKnot} {D : LinkChoices K} {D' : LinkChoices K'}
  {D'' : LinkChoices K''}

protected theorem symm (h : D.IsomorphicFixingTorus D') : D'.IsomorphicFixingTorus D :=
  let ⟨hD, hD', h⟩ := h
  ⟨hD', hD, h.symm⟩

protected theorem trans (h : D.IsomorphicFixingTorus D') (h' : D'.IsomorphicFixingTorus D'') :
    D.IsomorphicFixingTorus D'' :=
  let ⟨hD, _, h⟩ := h
  let ⟨_, hD'', h'⟩ := h'
  ⟨hD, hD'', h.trans h' (leftClass_surjective _ _) (rightClass_surjective _ _)⟩

end KnotContact.LinkChoices.IsomorphicFixingTorus
