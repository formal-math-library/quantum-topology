/-
The `(∞, n)`-category underlying the pointed higher Morita category of the proofs.
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.SegalTruncation
import Canon.Lemmas.Links3.Proofs.HigherCategory.TruncateTo

/-!
# The underlying `(∞, n)`-category of a pointed higher Morita category

The pointed higher Morita category of `E_n`-algebras in a symmetric monoidal `(∞, m + 1)`-category
is a diagram of `(n + 1 + m)`-uple simplicial spaces over finite pointed sets.  Its underlying
`(∞, n)`-category forgets the last `m` directions and then the direction of the maps of algebras.
At every finite pointed set this is the official truncation, taken twice.

## Main result

* `Published3.Links.UnderlyingCategory.underlyingNCategory_levels`
-/

universe u

open CategoryTheory HigherCat

namespace Published3.Links.UnderlyingCategory

/-- **The underlying `(∞, n)`-category** of a pointed higher Morita category is, at every finite
pointed set, the truncation to the first `n` directions of its truncation to the first `n + 1`. -/
theorem underlyingNCategory_levels {m n : ℕ} {C : Canon.SymmetricMonoidalHigherCategory.{u} m}
    {e : C.MonoidalUnit} (M : Canon.PointedMoritaCategory C e n) :
    M.underlyingNCategory.levels =
      (M.category.levels ⋙ NUpleSimplicialSpace.truncation (n + 1) m) ⋙
        NUpleSimplicialSpace.truncation n 1 := by
  rw [← TruncateTo.truncateTo_levels, ← SegalTruncation.truncate_levels]
  rfl

end Published3.Links.UnderlyingCategory
