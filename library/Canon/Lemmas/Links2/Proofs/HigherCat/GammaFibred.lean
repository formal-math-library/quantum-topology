/-
Families of Γ-categories in the proofs and special Γ-categories.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaPoints
import Canon.Published3.HigherCat.GammaCategory
import Mathlib.CategoryTheory.Products.Basic

/-!
# Families of Γ-categories

The proofs use functors `P` from `Γ × K` to categories. Such a functor is a family of Γ-categories,
one for every object `n` of `K`: the restriction of `P` to the objects `(⟨k⟩, n)`.

## Main statements

* `Published2.Links.GammaFibred.hasSegalEquivalences_iff`: the Segal functors of `P` are
  equivalences exactly when every Γ-category of the family is special.
* `Published2.Links.GammaFibred.ofPoint_eq`: the family of the images of an object under the Segal
  maps is its image under the official Segal functor.
-/

universe u

open CategoryTheory HigherCat Published3

namespace Published2.Links.GammaFibred

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}

/-- **The Segal functors of a family of Γ-categories are equivalences** in the sense of the proofs
exactly when all Γ-categories of the family are special. -/
theorem hasSegalEquivalences_iff :
    GammaFibred.HasSegalEquivalences P ↔
      ∀ n, GammaCategory.IsSpecial (Prod.sectL SegalGamma n ⋙ P) :=
  ⟨fun h n k => h k n, fun h k n => h n k⟩

/-- **The family of an object over `(⟨k⟩, n)` in the proofs** consists of the `k` components of its
image under the official Segal functor of the Γ-category at `n`. -/
theorem ofPoint_eq {k : ℕ} {n : K} (z : P.obj ((k : SegalGamma), n)) :
    GammaFibred.Fam.ofPoint z =
      ⟨k, (GammaCategory.segalFunctor (Prod.sectL SegalGamma n ⋙ P) k).obj z⟩ :=
  rfl

end Published2.Links.GammaFibred
