import Canon.Lemmas.InfinityCat.CatColimits.MapCocone
import Canon.Lemmas.InfinityCat.CatInftyTimes.Product

/-!
# Functors out of families of presentable infinity-categories

A diagram of finite families of presentable infinity-categories has the products of the families as
values in infinity-categories.  A cocone in the operad of presentable infinity-categories whose
vertex is one infinity-category is a functor out of the elements of these products that inverts
transport and preserves colimits separately in each variable.

## Main definitions

* `InfinityCat.PrLTensor.products G`: the products of the families of a diagram.
* `InfinityCat.PrLTensor.familyAt G s`, `InfinityCat.PrLTensor.productAt G s`: the family at a
  vertex and its product.
* `InfinityCat.PrLTensor.multilinearOnValues G E`: these functors with values in `E`.
* `InfinityCat.PrLTensor.liftedCocone G τ`: the cocone that a map out of a cylinder gives.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.PrLTensor

variable {S K : SSet.{u}} (G : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ PrLTensor.{w, u})

/-- The products of the families of a diagram. -/
abbrev products : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u} :=
  G ≫ inclusion ≫ CatInftyTimes.product

/-- The family at a vertex of a diagram. -/
def familyAt (s : S _⦋0⦌) : PresentableFamily.subcategory.{w, u}.Obj :=
  EnrichedFunctor.obj (G.app _ ⟨s⟩) ⟨⟨0⟩⟩

/-- The inclusion of the product of the family at a vertex in the elements. -/
def productAt (s : S _⦋0⦌) :
    piSSet (CatFamily.member (PresentableFamily.toCatFamily (familyAt G s))) ⟶
      catElements (products G) :=
  catElements.inclusion (products G) s

/-- The functors out of the elements of the products that invert the coCartesian edges and preserve
small colimits separately in each variable on every value. -/
def multilinearOnValues (E : SSet.{u}) : Set (((ihom (catElements (products G))).obj E) _⦋0⦌) :=
  {F | (∀ a, IsCoCartesianEdge (catElements.proj (products G)) a →
      E.IsInvertibleEdge ((homOfVertex F).app _ a)) ∧
    ∀ s, PreservesColimitsSeparately.{w} (productAt G s ≫ homOfVertex F)}

/-- The cocone that a map out of a cylinder gives. -/
abbrev liftedCocone (τ : K ⊗ Δ[1] ⟶ S) :
    SSet.uliftFunctor.{u + 1, u}.obj K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ PrLTensor.{w, u} :=
  liftedTime K ≫ SSet.uliftFunctor.{u + 1, u}.map τ ≫ G

end InfinityCat.PrLTensor
