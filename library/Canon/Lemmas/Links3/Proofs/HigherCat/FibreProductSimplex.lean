import Canon.Bridge.Proofs.HigherCat.HomotopyPullback

/-!
# The simplices of a homotopy fibre product

For maps `f : X ⟶ Z` and `g : Y ⟶ Z` of simplicial sets the proofs describe an `l`-simplex of the
homotopy fibre product by a simplex of `X`, a simplex of `Y` and a family of paths in `Z`, a map
from the cylinder of the standard simplex. These triples are the `l`-simplices of the official
homotopy fibre product `HigherCat.hoPullback f g`.

## Main results

* `Published3.Links.exists_equiv_hoPullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory HigherCat

namespace Published3.Links

/-- **The simplices of a homotopy fibre product.** The triples of the proofs are the simplices of
the official homotopy fibre product. The simplices of `X` and `Y` are the two projections, and the
family of paths is the simplex of the path space, with the two factors of the cylinder exchanged. -/
theorem exists_equiv_hoPullback {X Y Z : SSet.{u}} [SSet.KanComplex Z] (f : X ⟶ Z) (g : Y ⟶ Z)
    (l : SimplexCategoryᵒᵖ) :
    ∃ e : Canon.HomotopyFiberProductSimplex f g l ≃ (hoPullback f g).obj l, ∀ s,
      (hoPullback.fst f g).app l (e s) = s.fst ∧ (hoPullback.snd f g).app l (e s) = s.snd ∧
        (hoPullback.path f g).app l (e s) =
          SSet.yonedaEquiv (MonoidalClosed.curry ((β_ _ _).hom ≫ s.path)) :=
  ⟨Equiv.ofBijective _ (Bridge.fibreProductComparison_app_bijective f g l), fun s =>
    ⟨ConcreteCategory.congr_hom (congr_app (Bridge.fibreProductComparison_fst f g) l) s,
      ConcreteCategory.congr_hom (congr_app (Bridge.fibreProductComparison_snd f g) l) s,
      ConcreteCategory.congr_hom (congr_app (Bridge.fibreProductComparison_path f g) l) s⟩⟩

end Published3.Links
