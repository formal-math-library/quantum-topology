/-
The iterated extension of n-uple simplicial spaces: the two forms agree.
-/
import Canon.HigherCat.Duals.Witnesses.PicardExtension
import Canon.Published2.NUple.Extension

/-!
# The extension of an n-uple simplicial space by `k` constant directions

The functor `HigherCat.NUpleSimplicialSpace.iteratedExtensionFunctor n k`, which adds `k` constant
directions one after the other, is the official extension functor `Published2.NUple.extension n k`
(`iteratedExtensionFunctor_eq`).
-/

universe u

open HigherCat HigherCat.NUpleSimplicialSpace

namespace Published2.Links.NUple

/-- **Adding `k` constant directions one after the other is the official extension.** -/
theorem iteratedExtensionFunctor_eq (n k : ℕ) :
    iteratedExtensionFunctor.{u} n k = Published2.NUple.extension n k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (CategoryTheory.Functor.comp · (extensionFunctor (n + k))) ih

end Published2.Links.NUple
