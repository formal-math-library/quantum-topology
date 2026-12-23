/-
Pieces which consist of a part and of tubes around tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ProductFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Piece

/-!
# Covers by a part and tubes

A piece which arises from another one by cuts along slits consists of this piece and of four sets
with torus covers: the neighbourhoods of the slits on both sides of the cut.  All intersections are
connected, so frames of flat connections on the part extend to the piece, up to sign.

## Main definition

* `FurtherProofs.PropertyP.IsTubeCover l L O`: the cover.
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {P P' W : Piece (Fin 2 → ℤˣ) pairTwist} {l : P → W} {L O : Bool → Set W}

/-- The piece `W` consists of the image of `l` and of the sets `L b` and `O b`, which have torus
covers.  The sets `L b` meet the image in connected sets.  The sets `O b` meet the image only in the
sets `L b`, and these in connected sets. -/
structure IsTubeCover (l : P → W) (L O : Bool → Set W) : Prop where
  hasTorusCover_left (b : Bool) : HasTorusCover pairTwist (L b)
  hasTorusCover_right (b : Bool) : HasTorusCover pairTwist (O b)
  disjoint_left : Disjoint (L true) (L false)
  disjoint_right : Disjoint (O true) (O false)
  isPreconnected_preimage (b : Bool) : IsPreconnected (l ⁻¹' L b)
  isPreconnected_inter (b b' : Bool) : IsPreconnected (L b ∩ O b')
  exists_mem_left {x : P} {b : Bool} : l x ∈ O b → ∃ b', l x ∈ L b'
  exists_mem (z : W) : z ∈ range l ∨ ∃ b, z ∈ L b ∨ z ∈ O b

/-- The part may be replaced by a homeomorphic one. -/
theorem IsTubeCover.comp (h : IsTubeCover l L O) (k : P' ≃ₜ P) : IsTubeCover (l ∘ k) L O where
  hasTorusCover_left := h.hasTorusCover_left
  hasTorusCover_right := h.hasTorusCover_right
  disjoint_left := h.disjoint_left
  disjoint_right := h.disjoint_right
  isPreconnected_preimage b := k.isPreconnected_preimage.2 (h.isPreconnected_preimage b)
  isPreconnected_inter := h.isPreconnected_inter
  exists_mem_left := h.exists_mem_left
  exists_mem z := (h.exists_mem z).imp_left fun hz => k.surjective.range_comp l ▸ hz

end FurtherProofs.PropertyP
