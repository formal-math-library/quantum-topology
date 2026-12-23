import Canon.Lemmas.KnotContact.LegendrianTorus.Basic
import Canon.FurtherProofs.ConormalTorus

/-!
# Legendrian tori, as embeddings and as injective immersions

The torus is compact, so an injective immersion of it is an embedding.  The Legendrian embeddings of
`KnotContact` and the injective Legendrian immersions of `FurtherProofs.ConormalTorus` are
therefore the same maps, and the two notions of Legendrian isotopy agree.

## Main results

* `KnotContact.isLegendrianEmbedding_iff_conormalTorus`
* `KnotContact.legendrianIsotopic_iff_conormalTorus`
-/

open FurtherProofs

namespace KnotContact

/-- **Legendrian embeddings of the torus are its injective Legendrian immersions.** -/
theorem isLegendrianEmbedding_iff_conormalTorus {φ : Circle × Circle → Phase} :
    IsLegendrianEmbedding φ ↔ ConormalTorus.IsLegendrianEmbedding φ :=
  isLegendrianEmbedding_iff

/-- **The two notions of Legendrian isotopy agree**: through Legendrian embeddings and through
injective Legendrian immersions of the torus. -/
theorem legendrianIsotopic_iff_conormalTorus {Λ Λ' : Set Phase} :
    LegendrianIsotopic Λ Λ' ↔ ConormalTorus.LegendrianIsotopic Λ Λ' := by
  simp only [LegendrianIsotopic, isLegendrianEmbedding_iff_conormalTorus]
  rfl

end KnotContact
