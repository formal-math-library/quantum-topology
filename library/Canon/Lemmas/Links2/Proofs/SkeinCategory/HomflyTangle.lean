/-
The functor from framed tangles to the HOMFLY-PT skein category.
-/
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Published2.HomflySkeinCategory.TangleFunctor

/-!
# The functor from framed tangles to the HOMFLY-PT skein category

## Main results

* `Published2.Links.SkeinCategory.tangleFunctor_eq`: the functor of the proofs that sends a framed
  tangle to its class in the HOMFLY-PT skein category is the official one.
-/

namespace Published2.Links.SkeinCategory

open CategoryTheory

/-- **The class of a framed tangle**: for every field `k` and all parameters of the HOMFLY-PT skein
category, the functor `Homfly.SkeinCategory.tangleFunctor` of the proofs and the official functor
agree on all sign words and on all framed tangles. -/
theorem tangleFunctor_eq {k : Type*} [Field k] (x v : kˣ) (z δ : k) :
    Homfly.SkeinCategory.tangleFunctor x v z δ =
      Published2.HomflySkeinCategory.tangleFunctor x v z δ :=
  rfl

end Published2.Links.SkeinCategory
