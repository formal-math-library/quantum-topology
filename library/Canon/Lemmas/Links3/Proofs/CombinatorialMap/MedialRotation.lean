/-
The rotation of the medial map.
-/
import Canon.Lemmas.Graph.Cable.Basic
import Canon.Published3.CombinatorialMap.Medial

/-!
# The rotation of the medial map

The cable graphs of a link diagram are built from a rotation `Graph.Cable.medRot α` of the corners
of a map with the flip `α`.  It is the rotation of the official medial map.

## Main result

* `Published3.Links.MedialRotation.rot_medial`: the two rotations are equal.
-/

namespace Published3.Links.MedialRotation

/-- **The rotation of the corners of a map** is the rotation of the official medial map. -/
theorem rot_medial {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) :
    ⇑(CombinatorialMap.medial M).rot = Graph.Cable.medRot M.flip := by
  funext x
  obtain ⟨d, _ | _⟩ := x <;> rfl

end Published3.Links.MedialRotation
