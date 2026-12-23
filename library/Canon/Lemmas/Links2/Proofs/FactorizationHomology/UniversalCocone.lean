import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Colimit
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Converse
import Canon.Published2.OperadicNerve.Active

/-!
# Universal cocones of locally presentable linear categories

For a diagram of locally presentable linear categories the proofs write a cocone as a functor at
every vertex, an isomorphism at every edge and an equation at every triangle, and they say when it
is universal.  These are the official colimit cocones in the ∞-category of locally presentable
linear categories.  The morphisms of families that the proofs call unary are the active ones.

## Main results

* `Published2.Links.FactorizationHomology.isUnaryHom_iff`
* `Published2.Links.FactorizationHomology.isUniversal_cocone_iff`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial InfinityCat PrTensor
open FactorizationHomology.Bridge FactorizationHomology.Bridge.CellMap

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k]

/-- **Unary morphisms are active**: a morphism of families of locally presentable linear categories
discards no member exactly if its map of pointed finite sets is officially active. -/
theorem isUnaryHom_iff {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    IsUnaryHom f ↔
      OperadicNerve.IsActive (m := FinPtd.of X.1) (n := FinPtd.of Y.1) (PrOp.Fam.Hom.index f) :=
  Iff.rfl

/-- **Universal cocones are colimit cocones.**  Let `h` be a diagram of shape `K ⊗ Δ[1]` of locally
presentable linear categories that is constant at the upper end.  The cocone of functors and
isomorphisms that it contains is universal, as the proofs understand it, exactly if `h` is
officially a colimit cocone. -/
theorem isUniversal_cocone_iff {K : SSet.{w + 2}}
    (h : K ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
    {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌} (hx : SSet.ι₁ ≫ h = SSet.const x) :
    (cocone _ (isUnary_ofHom_ι h) (exists_const h hx)).IsUniversal ↔ IsColimitCocone h x :=
  ⟨isColimitCocone_of_isUniversal h hx _ rfl, isUniversal_of_isColimitCocone h _ rfl⟩

end Published2.Links.FactorizationHomology
