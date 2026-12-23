import Canon.Lemmas.HigherCat.HoPullbackTwoSteps
import Canon.Published2.Decalage.Projection
import Canon.Published2.Undercategory

/-!
# The cells of an undercategory with degenerate rows

Let `X` be a simplicial object in n-uple simplicial spaces. A cell of the undercategory of a map
`U ⟶ X` in the level `(a, k)` is a cell of `X` in the level `(1 + a, k)` whose first vertex is the
image of an object of `U`. Without its first vertex it is a cell of `X` in the level `(a, k)`. The
cells for which that one is degenerate in the later directions form the homotopy fibre product of
the undercategory and of `X_{a, 0}` over `X_{a, k}`.

## Main definitions

* `Published2.Links.Undercategory.degenerateUnder n`: these cells, as a functor of the map.
* `Published2.Links.Undercategory.unitDegenerateUnder n`: the same for the undercategory of the
  unit.

## Main results

* `degenerateUnder_obj`: the homotopy fibre product at each level.
* `degenerateUnderIso`, `unitDegenerateUnderIso`: it is one homotopy fibre product over a product.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace Published2.Links.Undercategory

variable (n : ℕ)

/-- A natural map of simplicial objects in n-uple simplicial spaces, as a map of their levels. -/
abbrev levels {n : ℕ} {E : Type*} [Category* E]
    {F G : E ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)} (τ : F ⟶ G) :
    Functor.uncurry.obj (Functor.uncurry.obj F) ⟶ Functor.uncurry.obj (Functor.uncurry.obj G) :=
  Functor.uncurry.map (Functor.uncurry.map τ)

/-- The first vertex of the cells with one vertex more. -/
abbrev vertexMap := levels (Functor.whiskerLeft Arrow.rightFunc
  (Decalage.vertex (NUpleSimplicialSpace.{u} n)))

/-- The cells without their first vertex. -/
abbrev projMap := levels (Functor.whiskerLeft Arrow.rightFunc
  (Decalage.proj (NUpleSimplicialSpace.{u} n)))

/-- The degenerate cells of the images of the objects of the source. -/
abbrev pointMap := levels (Functor.whiskerRight
  (Functor.whiskerLeft (Arrow.leftFunc ⋙ (evaluation _ _).obj (op ⦋0⦌)) (zeroDegeneracies.{u} n) ≫
    Functor.whiskerRight Arrow.leftToRight ((evaluation _ _).obj (op ⦋0⦌)))
  (SimplicialObject.const _))

/-- The cells of the target that are degenerate in the later directions. -/
abbrev rowMap := levels (Functor.whiskerLeft Arrow.rightFunc
  ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).map (zeroDegeneracies.{u} n)))

/-- The cells of the undercategory that are degenerate in the later directions when their first
vertex is left out. -/
def degenerateUnder : Arrow (SimplicialObject (NUpleSimplicialSpace.{u} n)) ⥤
    SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  Functor.curry.obj (Functor.curry.obj (hoPullbackFunctor
    (hoPullbackFunctor.fst (vertexMap.{u} n) (pointMap.{u} n) ≫ projMap.{u} n) (rowMap.{u} n)))

/-- At each level they are the homotopy fibre product of the undercategory and of the cells of the
target in the first row. -/
theorem degenerateUnder_obj (f : Arrow (SimplicialObject (NUpleSimplicialSpace.{u} n)))
    (a : SimplexCategoryᵒᵖ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (((degenerateUnder n).obj f).obj a).obj k =
      hoPullback ((hoPullback.fst _ _ : (((Published2.Undercategory.under n).obj f).obj a).obj k ⟶
        (((Decalage.dec _).obj f.right).obj a).obj k) ≫
          (((Decalage.proj _).app f.right).app a).app k)
        ((f.right.obj a).map (toZero k.unop).op) :=
  rfl

/-- They can also be described by one homotopy fibre product over a product. -/
abbrev productUnder : Arrow (SimplicialObject (NUpleSimplicialSpace.{u} n)) ⥤
    SimplicialObject (NUpleSimplicialSpace.{u} n) :=
  Functor.curry.obj (Functor.curry.obj (hoPullbackFunctor
    (lift (projMap.{u} n) (vertexMap.{u} n)) (rowMap.{u} n ⊗ₘ pointMap.{u} n)))

/-- The two descriptions agree. -/
def productUnderIso : productUnder.{u} n ≅ degenerateUnder.{u} n :=
  Functor.curry.mapIso (Functor.curry.mapIso (hoPullbackFunctorTwoSteps
    (projMap.{u} n) (vertexMap.{u} n) (rowMap.{u} n) (pointMap.{u} n)).symm)

/-- The morphisms of Segal's category `Γ` out of `⟨0⟩`, as a functor of their end. -/
private def fromZero : SegalGamma ⥤ Arrow SegalGamma where
  obj m := Arrow.mk (SegalGamma.unitHom m)
  map f := Arrow.homMk (𝟙 _) f (SegalGamma.hom_zero_ext _ _)

/-- A functor of maps, applied to the maps out of the value at `⟨0⟩` of a functor from Segal's
category. -/
def atUnit (D : Arrow (SimplicialObject (NUpleSimplicialSpace.{u} n)) ⥤
      SimplicialObject (NUpleSimplicialSpace.{u} n)) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) ⥤
      (SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :=
  (Functor.whiskeringRight _ _ _).obj (splitFirst n) ⋙ Functor.mapArrowFunctor _ _ ⋙
    (Functor.whiskeringLeft _ _ _).obj fromZero ⋙
      (Functor.whiskeringRight _ _ _).obj (D ⋙ joinFirst n)

/-- The undercategory of the unit consists of the undercategories of these maps. -/
theorem unitUnder_eq : Published2.Undercategory.unitUnder.{u} n =
    atUnit n (Published2.Undercategory.under n) :=
  rfl

/-- The two descriptions agree for the maps out of the value at `⟨0⟩`. -/
def atUnitIso : atUnit.{u} n (productUnder n) ≅ atUnit n (degenerateUnder n) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
    ((Functor.whiskeringRight _ _ _).mapIso
      (Functor.isoWhiskerRight (productUnderIso n) (joinFirst n)))))

end Published2.Links.Undercategory
