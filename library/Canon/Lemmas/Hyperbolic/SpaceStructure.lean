/-
The hyperbolic structures of hyperbolic space and of its open subsets.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Geometry.GX.Atlas
import Canon.Lemmas.Hyperbolic.ManifoldStructure

/-!
# The hyperbolic structures of hyperbolic space and of its open subsets

Hyperbolic space is a hyperbolic manifold, with the structure for which the identity is a
chart, and so is each of its open subsets, with the structure for which the inclusion is a
chart.

## Main definitions

* `Hyperbolic.Space.selfStructure d`: the hyperbolic structure of hyperbolic space `Hᵈ`.
* `Hyperbolic.Space.openStructure hU`: the hyperbolic structure of an open subset `U` of `Hᵈ`.
-/

noncomputable section

namespace Hyperbolic.Space

/-- The hyperbolic structure of hyperbolic space `Hᵈ` itself: the structure for which the
identity is a chart. -/
def selfStructure (d : ℕ) : ManifoldStructure d (Space d) :=
  .ofStructure (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d)
    (Homeomorph.refl (Space d)).isLocalHomeomorph)

/-- The hyperbolic structure of an open subset `U` of hyperbolic space `Hᵈ`: the structure for
which the inclusion of `U` is a chart. -/
def openStructure {d : ℕ} {U : Set (Space d)} (hU : IsOpen U) : ManifoldStructure d U :=
  .ofStructure (GX.Structure.ofLocalHomeomorph (Space d ≃ᵢ Space d)
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)

/-- A chart of an open subset `U` of hyperbolic space that is the inclusion on its domain is a
chart of the hyperbolic structure of `U`. -/
theorem mem_atlas_openStructure {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    {φ : OpenPartialHomeomorph U (Space d)} (hφ : ∀ x ∈ φ.source, φ x = x) :
    φ ∈ (openStructure hU).atlas :=
  GX.Structure.mem_atlas_ofLocalHomeomorph hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph hφ

end Hyperbolic.Space
