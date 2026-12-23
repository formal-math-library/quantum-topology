/-
Hyperbolic space as a hyperbolic manifold.
-/
import Canon.Lemmas.Hyperbolic.PlaneMarking
import Canon.Published3.Hyperbolic.SpaceStructure

/-!
# The hyperbolic structure of hyperbolic space

The structure of hyperbolic space pulled back along the identity is the one whose charts are the
maps which agree near each point with an isometry.

## Main results

* `Published3.Links.PlaneMarking.manifoldStructure_eq`: the two structures are equal.
-/

namespace Published3.Links.PlaneMarking

open _root_.Hyperbolic

/-- Two hyperbolic structures with the same charts are equal. -/
theorem eq_of_atlas_eq {d : ℕ} {M : Type*} [TopologicalSpace M] :
    ∀ {S T : ManifoldStructure d M}, S.atlas = T.atlas → S = T
  | ⟨⟨_, _, _, _⟩, _, _⟩, ⟨⟨_, _, _, _⟩, _, _⟩, rfl => rfl

/-- **Hyperbolic space as a hyperbolic manifold**: the structure pulled back along the identity is
the official one. -/
theorem manifoldStructure_eq (d : ℕ) :
    Hyperbolic.Space.manifoldStructure d = Published3.Hyperbolic.spaceStructure d :=
  eq_of_atlas_eq (Set.ext fun _ => Hyperbolic.Space.mem_atlas_manifoldStructure_iff)

end Published3.Links.PlaneMarking
