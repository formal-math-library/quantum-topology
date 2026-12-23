import Canon.Lemmas.Links3.Proofs.HigherCategory.UnderlyingCore
import Canon.Published3.SegalSpace.Core

/-!
# The inclusion of the core of a complete n-uple Segal space

The core of a complete `n`-uple Segal space `X` is its underlying `n`-fold Segal space. The official
map from the underlying `n`-fold Segal space to `X` is the inclusion of the core.

## Main results

* `Published3.Links.CoreInclusion.existsUnique_comp_coreι`
-/

universe u

open CategoryTheory HigherCat
open Canon.MultiSimplicialSpace (core coreι)

namespace Published3.Links.CoreInclusion

variable {n : ℕ} {X : Canon.MultiSimplicialSpace.{u} n}

/-- **The inclusion of the core.** For a complete `n`-uple Segal space `X` the official map from the
underlying `n`-fold Segal space to `X` is, in exactly one way, a levelwise weak equivalence to the
core followed by the inclusion of the core. -/
theorem existsUnique_comp_coreι (hC : ∀ i k, (X.direction i k).IsCompleteSegalSpace)
    (hX : Canon.IsInjectivelyFibrant X) :
    ∃! φ : (underlyingSegal n).obj X ⟶ core X, φ ≫ coreι X = SegalSpace.underlyingι X ∧
      ∀ K, HigherCat.IsWeakEquivalence (φ.app K) :=
  UnderlyingCore.existsUnique_toCore hC hX

end Published3.Links.CoreInclusion
