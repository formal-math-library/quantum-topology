import Canon.Lemmas.InfinityCat.NerveBarSections

/-!
# Maps of groups of sections

A map of simplicial diagrams of modules induces a map of their groups of sections.

## Main definitions

* `InfinityCat.RelativeNerve.sectionsMap`
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite AlgebraicTopology InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

variable {k : Type v} [Ring k] {I : Type u} [SmallCategory I]
  {G G' : SimplicialObject (I ⥤ ModuleCat.{max u v} k)}

/-- The map of groups of sections of a map of diagrams. -/
def sectionsMap (f : G ⟶ G') : sectionsGroup G ⟶ sectionsGroup G' :=
  Functor.whiskerLeft (barTimes k I).op (preadditiveYoneda.map f)

/-- The values of the image of a section. -/
@[simp]
theorem value_sectionsMap (f : G ⟶ G') {j n : SimplexCategory}
    (z : (sectionsGroup G).obj (op j)) {i : I} (x : OverSimplex (𝟙 (nerve I)) i n) (s : n ⟶ j) :
    value ((sectionsMap f).app (op j) z) x s = (f.app (op n)).app i (value z x s) :=
  rfl

/-- A map of sections of a monomorphism of diagrams is injective. -/
theorem sectionsMap_injective (f : G ⟶ G') [Mono f] (j : SimplexCategoryᵒᵖ) :
    Function.Injective ((sectionsMap f).app j) := fun _ _ h => (cancel_mono f).1 h

end InfinityCat.RelativeNerve
