import Canon.Lemmas.InfinityCat.TypeFamiliesColimits
import Canon.Lemmas.InfinityCat.CutBaseChange

/-!
# The types with `n` compatible tensor products

The pullback of the symmetric monoidal infinity-category of finite families of types, the
types with the disjoint union as tensor product, along the nerve of the cut functor from the
opposite of `Δⁿ` to pointed finite sets is an infinity-category with `n` compatible tensor
products, all of them the disjoint union.  It is not thin: an algebra in it is a type, a
bimodule over two algebras is a type with maps from both, and a tensor product over an algebra
is a pushout.

## Main definitions and results

* `InfinityCat.TypeFam.deltaProj`, `InfinityCat.TypeFam.deltaFst`,
  `InfinityCat.TypeFam.isPullback_deltaProj`: the pullback square.
* `InfinityCat.TypeFam.isDeltaMonoidal_deltaProj`: the types with `n` compatible tensor
  products are an infinity-category with `n` compatible tensor products.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeFam

/-- The types with `n` compatible tensor products, all of them the disjoint union: the pullback
of the symmetric monoidal infinity-category of finite families of types along the nerve of the
cut functor, with its projection to the nerve of the opposite of `Δⁿ`. -/
noncomputable abbrev deltaProj (n : ℕ) :
    pullback proj (NDelta.cut.{1} n) ⟶ NDelta.{1} n :=
  pullback.snd _ _

/-- The projection from the types with `n` compatible tensor products to the finite families
of types. -/
noncomputable abbrev deltaFst (n : ℕ) :
    pullback proj (NDelta.cut.{1} n) ⟶ nerve TypeFam :=
  pullback.fst _ _

/-- The square defining the types with `n` compatible tensor products is a pullback square. -/
theorem isPullback_deltaProj (n : ℕ) :
    IsPullback (deltaFst n) (deltaProj n) proj (NDelta.cut.{1} n) :=
  IsPullback.of_hasPullback _ _

/-- The types with `n` compatible tensor products are an infinity-category with `n` compatible
tensor products. -/
theorem isDeltaMonoidal_deltaProj (n : ℕ) : IsDeltaMonoidal n (deltaProj n) :=
  isDeltaMonoidal_of_isPullback_cut (isPullback_deltaProj n) inferInstance

end TypeFam

end InfinityCat
