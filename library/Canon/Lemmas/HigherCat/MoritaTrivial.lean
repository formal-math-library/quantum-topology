import Canon.HigherCat.HigherMorita
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.InfinityCat.TrivialTensor

/-!
# The Morita category of the identity of the base

For the identity of the base `N((Δⁿ)ᵒᵖ)`, the trivial infinity-category with `n` compatible
tensor products, the constant uple space at the point is a Morita category: the identity is
monoidal with good relative tensor products, the uple space of composite algebras is the
point, and the point is complete.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace HigherCat

variable {n : ℕ}

/-- For the identity of the base, the constant uple space at the point is a Morita category:
there is one algebra, and its only bimodules and maps are identities. -/
theorem isHigherMoritaCategory_id_const_point :
    IsHigherMoritaCategory (𝟙 (NDelta.{u} n))
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u})) :=
  ⟨isDeltaMonoidal_of_isIso _, hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_of_isIso _,
    _, (underlyingSegalCounit (n + 1)).app _, isAlgUple_id_const_point,
    isCompletion_underlyingSegalCounit_const_point (n + 1)⟩

end HigherCat
