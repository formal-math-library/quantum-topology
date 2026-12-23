/-
The points of a space with a doubled subset.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Bundle

/-!
# The points of a doubled space

The space `NonHausdorffDouble S p`, built from a space `X`, a subset `S` and a map `p` from a
space `E` to `S`, has two kinds of points: the points of `E`, and the points of `X` off `S`.
-/

namespace SingularInstanton

open Set Topology

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {S : Set X}

/-- The point of the doubled space given by a point of the cover of `S`. -/
def ofCover (p : E → S) (e : E) : NonHausdorffDouble S p :=
  ⟨Sum.inr e, fun _ h => absurd h Sum.inr_ne_inl⟩

/-- The point of the doubled space given by a point of `X` off `S`. -/
def ofCompl (p : E → S) (x : X) (hx : x ∉ S) : NonHausdorffDouble S p :=
  ⟨Sum.inl x, fun _ h => Sum.inl_injective h ▸ hx⟩

/-- The points of the cover depend continuously on the point, as points of the doubled
space. -/
theorem continuous_ofCover (p : E → S) : Continuous (ofCover p) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, -, hV, -, rfl⟩
  exact hV

/-- The points of the doubled space whose coordinate in `X` or in the cover lies in an open
set `U` of `X` or in an open set `V` of the cover with image `U ∩ S` form an open set. -/
theorem isOpen_setOf_elim (p : E → S) {U : Set X} {V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : p '' V = Subtype.val ⁻¹' U) :
    IsOpen {q : NonHausdorffDouble S p | Sum.elim (· ∈ U) (· ∈ V) q.toSum} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, V, hU, hV, hUV, rfl⟩

end SingularInstanton
