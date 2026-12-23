import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Category
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Full
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkIsomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkOperations

/-!
# The part of the constructible bundles whose link maps are constructible bundles

## Main definitions

* `HigherFusion.ConstructibleBundle.linkedBundles`: the constructible bundles whose link maps are
  constructible bundles, as a property that restrictions keep.

## Main results

* `HigherFusion.ConstructibleBundle.HasConstructibleLinks.of_iso`: isomorphisms keep this property.
-/

open CategoryTheory

namespace HigherFusion.ConstructibleBundle

/-- The constructible bundles whose link maps are constructible bundles. -/
def linkedBundles : StableProperty where
  holds X := X.HasConstructibleLinks
  pull α _ h := h.pull (Region.isSmooth_simplexMap α)
  reindex θ _ h := h.reindex θ

/-- Bundles that are isomorphic to one whose link maps are constructible bundles have this
property. -/
theorem HasConstructibleLinks.of_iso {P : ParameterSpace} [FiniteDimensional ℝ P.Vec] {n : ℕ}
    {X Y : ConstructibleBundle P n} (e : X ≅ Y) (h : X.HasConstructibleLinks) :
    Y.HasConstructibleLinks :=
  ((chainEquiv P 1 n).symm ((HigherCat.IsoChain.equivFunctor 1).symm
    (ComposableArrows.mk₁ (CoreHom.mk e)))).hasConstructibleLinks (d := 0) (e := 1) h

end HigherFusion.ConstructibleBundle
