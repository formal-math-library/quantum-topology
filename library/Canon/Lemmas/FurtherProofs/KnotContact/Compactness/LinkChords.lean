/-
The chords of a link as chords of the cone over it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds

/-!
# Chords of a link and of the cone over it

The unit covectors of the cone over the link of a knot and a point are the points of the link, so
the two have the same chords.

## Main definition

* `KnotContact.Compactness.Chord.linkEquiv`
-/

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space}

/-- The unit covectors of the cone over a link are on the link. -/
theorem mem_union_of_norm_eq_one {x : Phase} (hx : x ∈ conormalCone K ∪ fibreCone p)
    (h : ‖x.2‖ = 1) : x ∈ unitConormal K ∪ unitFibre p :=
  hx.imp (fun ⟨_, s, h1, h2⟩ => ⟨s, h1, h, h2⟩) fun h1 => ⟨h1.1, h⟩

/-- The chords of a link are those of the cone over it. -/
@[simps apply]
def Compactness.Chord.linkEquiv : LinkChord K p ≃ Chord (conormalCone K ∪ fibreCone p) where
  toFun := Chord.ofLinkChord
  invFun c := ⟨c.start, c.length, c.length_pos, mem_union_of_norm_eq_one c.start_mem c.norm_start,
    mem_union_of_norm_eq_one c.finish_mem c.norm_start⟩
  left_inv _ := rfl
  right_inv _ := rfl

end KnotContact

end
