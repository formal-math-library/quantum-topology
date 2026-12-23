/-
The homology of a point, on which the identity and its negative differ.
-/
import Canon.Lemmas.SingularHomology.RelativeEmpty

/-!
# Signs on the homology of a point

The integral homology of a point in degree `0` is `ℤ`, so multiplication by `-1` is not the identity
there.  This tells an isomorphism of homology from its negative.

## Main results

* `Published2.LocalHomology.id_ne_neg_id_of_unique`: the identity of `H_0(X, A; ℤ)` is not its
  negative, for a one-point space `X` and the empty subset `A`.
-/

open CategoryTheory TopCat

namespace Published2.LocalHomology

/-- The identity of the integral homology in degree `0` of a one-point space relative to an empty
subspace is not its negative. -/
theorem id_ne_neg_id_of_unique (X : TopCat.{0}) [Unique X] (A : Set X) [IsEmpty A] :
    𝟙 ((relativeSingularHomologyFunctor ℤ 0).obj (pair X A)) ≠ -𝟙 _ := by
  intro h
  let e := relativeSingularHomologyZeroIsoOfUnique ℤ A
  have h1 : 𝟙 (ModuleCat.of ℤ ℤ) = -𝟙 _ := by
    rw [← e.inv_hom_id, ← Preadditive.neg_comp]
    have h2 := congrArg (e.inv ≫ ·) h
    rw [Category.comp_id, Preadditive.comp_neg, Category.comp_id] at h2
    rw [← h2]
  have h3 : (1 : ℤ) = -1 := congrArg (fun φ => φ.hom (1 : ℤ)) h1
  omega

end Published2.LocalHomology
